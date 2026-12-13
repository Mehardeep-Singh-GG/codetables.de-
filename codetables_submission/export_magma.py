#!/usr/bin/env python3
"""
Submission-packet exporter for codetables.de (Magma), the SDP tables of
Angles Munne--Huber, and the Error Correction Zoo.

Contract
--------
* Reads ONLY promoted certificates `certificates/*.json` (never `certificates/staging/`).
* Verifies SHA-256 digests against `certificates/SHA256SUMS.txt` (mandatory with --strict-sha256).
* Re-checks every stabilizer certificate in exact F_p arithmetic BEFORE exporting it
  (rank = m(n-k), trace-symplectic self-orthogonality, witness weight / membership), and
  every CWS certificate against the exact Knill--Laflamme criterion. Any failure aborts the
  export: nothing inconsistent is ever written.
* Upper-bound certificates are summarized from their explicit parameter fields only; missing
  fields abort the export instead of being guessed.
* Database-reconciliation certificates (e.g. Huber--Grassl 2020 q=5 shadow bounds, subcode
  monotonicity) are segregated from primary results.
* The generated Magma scripts use only elementary Magma linear algebra for the mandatory
  checks.  Magma is not installed on the build machine, so the scripts are not executed
  locally; the identical checks are mirrored in exact Python arithmetic here.

Certificate schema (aligned with certificates/verify_all.py)
-----------------------------------------------------------
stabilizer: certificate_type="stabilizer", parameters{q,p,m,n,k,d_claimed,is_pure,...},
            field_spec{poly=[c_0..c_m] (low degree first)}, matrix_format in
            {"fp_xz_split" (default), "fp_interleaved", "fq_xz_split"},
            stabilizer_matrix (m(n-k) x 2nm over F_p) or stabilizer_matrix_fq ((n-k) x 2n),
            exact_checks{witness_logical, d_perp, d_actual, ...}
cws:        certificate_type="cws", parameters{n,K,d_claimed,is_pure}, graph_adjacency, codewords
farkas/sdp: certificate_type in {"farkas","hxrx_split_lp","rxry_split_lp","sdp"},
            parameters or problem {q, n, d (or d_ruled_out), k or K, ...}
"""

from __future__ import annotations

import argparse
import copy
import hashlib
import json
import sys
import tempfile
from itertools import combinations, product
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

HUBER_GRASSL_2020_Q5_SYNC = {(5, 27, 1), (5, 28, 0), (5, 31, 1), (5, 32, 0), (5, 35, 1), (5, 36, 0)}
Q2_SUBCODE_RECONCILIATION = {(2, 68, 16), (2, 96, 50), (2, 113, 73), (2, 252, 216)}
FARKAS_KINDS = {"farkas", "hxrx_split_lp", "rxry_split_lp", "lp"}
SDP_KINDS = {"sdp"}


class ExportError(RuntimeError):
    pass


# ---------------------------------------------------------------------------
# Hashing
# ---------------------------------------------------------------------------

def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def load_sha256sums(cert_dir: Path) -> Dict[str, str]:
    sums_path = cert_dir / "SHA256SUMS.txt"
    mapping: Dict[str, str] = {}
    if not sums_path.exists():
        return mapping
    for raw in sums_path.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split()
        if len(parts) >= 2:
            mapping[Path(parts[-1].lstrip("*")).name] = parts[0].lower()
    return mapping


# ---------------------------------------------------------------------------
# Exact F_p and F_p[x]/(f) arithmetic
# ---------------------------------------------------------------------------

def is_prime(p: int) -> bool:
    return p >= 2 and all(p % r for r in range(2, int(p ** 0.5) + 1))


def poly_mulmod(a: Sequence[int], b: Sequence[int], f: Sequence[int], p: int) -> List[int]:
    """Product of a, b in F_p[x]/(f); f monic of degree m, coefficients low-degree first."""
    m = len(f) - 1
    prod = [0] * (len(a) + len(b) - 1 if a and b else 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                prod[i + j] = (prod[i + j] + ai * bj) % p
    inv_lead = pow(f[m], p - 2, p)
    for deg in range(len(prod) - 1, m - 1, -1):
        c = prod[deg] % p
        if c:
            c = (c * inv_lead) % p
            for j in range(m + 1):
                prod[deg - m + j] = (prod[deg - m + j] - c * f[j]) % p
    out = (prod + [0] * m)[:m]
    return [x % p for x in out]


def poly_powmod(a: Sequence[int], e: int, f: Sequence[int], p: int) -> List[int]:
    m = len(f) - 1
    res = [1] + [0] * (m - 1)
    base = list(a) + [0] * (m - len(a))
    while e:
        if e & 1:
            res = poly_mulmod(res, base, f, p)
        base = poly_mulmod(base, base, f, p)
        e >>= 1
    return res


def is_irreducible(f: Sequence[int], p: int) -> bool:
    """Brute-force irreducibility test (degrees used here are tiny)."""
    m = len(f) - 1
    if m == 1:
        return f[1] % p != 0
    for deg in range(1, m // 2 + 1):
        for coeffs in product(range(p), repeat=deg):
            g = list(coeffs) + [1]
            # polynomial remainder f mod g
            r = [x % p for x in f]
            for d in range(len(r) - 1, deg - 1, -1):
                c = r[d]
                if c:
                    for j in range(deg + 1):
                        r[d - deg + j] = (r[d - deg + j] - c * g[j]) % p
            if all(x == 0 for x in r[:deg]):
                return False
    return True


def trace_gram(f: Sequence[int], p: int) -> List[List[int]]:
    """T[a][b] = Tr_{F_q/F_p}(alpha^(a+b)) for the polynomial basis 1, alpha, ..., alpha^(m-1)."""
    m = len(f) - 1
    if m == 1:
        return [[1]]

    def trace(elem: List[int]) -> int:
        acc = [0] * m
        cur = list(elem)
        for _ in range(m):
            acc = [(x + y) % p for x, y in zip(acc, cur)]
            cur = poly_powmod(cur, p, f, p)
        if any(acc[1:]):
            raise ExportError("Trace computation left F_p (field polynomial invalid)")
        return acc[0]

    T = [[0] * m for _ in range(m)]
    alpha = [0, 1] + [0] * (m - 2)
    for a in range(m):
        for b in range(m):
            T[a][b] = trace(poly_powmod(alpha, a + b, f, p))
    return T


def expand_fq(val: Any, p: int, m: int) -> List[int]:
    if isinstance(val, list):
        if len(val) != m:
            raise ExportError(f"F_q element {val} has length != {m}")
        return [int(x) % p for x in val]
    if isinstance(val, int):
        out, t = [], val
        for _ in range(m):
            out.append(t % p)
            t //= p
        if t:
            raise ExportError(f"F_q element {val} out of range")
        return out
    raise ExportError(f"Unsupported F_q element {val!r}")


def rref_rank(rows: List[List[int]], p: int) -> Tuple[List[List[int]], List[int]]:
    M = [list(r) for r in rows]
    piv: List[int] = []
    r = 0
    ncols = len(M[0]) if M else 0
    for c in range(ncols):
        sel = next((i for i in range(r, len(M)) if M[i][c] % p), None)
        if sel is None:
            continue
        M[r], M[sel] = M[sel], M[r]
        inv = pow(M[r][c], p - 2, p)
        M[r] = [(x * inv) % p for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] % p:
                fac = M[i][c]
                M[i] = [(x - fac * y) % p for x, y in zip(M[i], M[r])]
        piv.append(c)
        r += 1
        if r == len(M):
            break
    return M[:r], piv


# ---------------------------------------------------------------------------
# Stabilizer certificates
# ---------------------------------------------------------------------------

def decode_stabilizer(cert: Dict[str, Any]) -> Dict[str, Any]:
    prm = cert["parameters"]
    q, p, m = int(prm["q"]), int(prm["p"]), int(prm["m"])
    n, k, d = int(prm["n"]), int(prm["k"]), int(prm["d_claimed"])
    if not is_prime(p) or p ** m != q:
        raise ExportError(f"Inconsistent field parameters q={q}, p={p}, m={m}")
    f = [int(c) % p for c in cert["field_spec"]["poly"]]
    while len(f) > 1 and f[-1] == 0:
        f.pop()
    if len(f) - 1 != m or not is_irreducible(f, p):
        raise ExportError(f"field_spec.poly {f} is not irreducible of degree {m} over F_{p}")

    fmt = cert.get("matrix_format", "fp_xz_split")
    width = 2 * n * m

    def xz_to_interleaved(row: List[int]) -> List[int]:
        if len(row) != width:
            raise ExportError(f"Row width {len(row)} != {width}")
        out: List[int] = []
        for i in range(n):
            out.extend(row[i * m:(i + 1) * m])
            out.extend(row[n * m + i * m:n * m + (i + 1) * m])
        return out

    H: List[List[int]] = []
    if "stabilizer_matrix_fq" in cert or fmt == "fq_xz_split":
        raw = cert.get("stabilizer_matrix_fq", cert.get("stabilizer_matrix"))
        if len(raw) != n - k:
            raise ExportError(f"Expected {n-k} F_q rows, got {len(raw)}")
        alpha = [0, 1] + [0] * (m - 2) if m > 1 else [1]
        for rv in raw:
            if len(rv) != 2 * n:
                raise ExportError("F_q row width != 2n")
            elems = [expand_fq(v, p, m) for v in rv]
            for s in range(m):
                row: List[int] = []
                for i in range(n):
                    row.extend(elems[i])
                    row.extend(elems[n + i])
                H.append(row)
                if s + 1 < m:
                    elems = [poly_mulmod(e, alpha, f, p) for e in elems]
    else:
        raw = cert["stabilizer_matrix"]
        for row in raw:
            row = [int(x) % p for x in row]
            if fmt == "fp_interleaved":
                if len(row) != width:
                    raise ExportError("Row width mismatch")
                H.append(row)
            elif fmt == "fp_xz_split":
                H.append(xz_to_interleaved(row))
            else:
                raise ExportError(f"Unknown matrix_format {fmt}")

    wit_raw = cert.get("exact_checks", {}).get("witness_logical")
    if wit_raw is None:
        raise ExportError("Missing exact_checks.witness_logical")
    if isinstance(wit_raw, dict):
        wx: List[int] = []
        wz: List[int] = []
        for vx, vz in zip(wit_raw["x"], wit_raw["z"]):
            wx.extend(expand_fq(vx, p, m))
            wz.extend(expand_fq(vz, p, m))
        wit = xz_to_interleaved(wx + wz)
    elif len(wit_raw) == width:
        w = [int(x) % p for x in wit_raw]
        wit = w if fmt == "fp_interleaved" else xz_to_interleaved(w)
    elif len(wit_raw) == 2 * n and m > 1:
        elems = [expand_fq(v, p, m) for v in wit_raw]
        wit = []
        for i in range(n):
            wit.extend(elems[i])
            wit.extend(elems[n + i])
    else:
        raise ExportError(f"Invalid witness length {len(wit_raw)}")

    return {
        "q": q, "p": p, "m": m, "n": n, "k": k, "d": d,
        "is_pure": prm.get("is_pure"),
        "is_errata": bool(prm.get("is_errata", False)),
        "old_dL": prm.get("codetables_old_dL"), "old_dU": prm.get("codetables_old_dU"),
        "poly": f, "H": H, "witness": wit,
        "d_perp": cert.get("exact_checks", {}).get("d_perp"),
        "d_actual": cert.get("exact_checks", {}).get("d_actual"),
    }


def mirror_check_stabilizer(info: Dict[str, Any]) -> None:
    """Exact F_p re-check of everything the Magma script asserts."""
    p, m, n, k, d = info["p"], info["m"], info["n"], info["k"], info["d"]
    H, w = info["H"], info["witness"]
    r = m * (n - k)
    if len(H) != r:
        raise ExportError(f"Expected {r} F_p rows, got {len(H)}")
    Hr, piv = rref_rank(H, p)
    if len(piv) != r:
        raise ExportError(f"Rank {len(piv)} != m(n-k) = {r}")
    T = trace_gram(info["poly"], p)
    info["trace_gram"] = T

    def ts(u: Sequence[int], v: Sequence[int]) -> int:
        acc = 0
        for i in range(n):
            b = 2 * m * i
            for a in range(m):
                for e in range(m):
                    t = T[a][e]
                    if t:
                        acc += t * (u[b + a] * v[b + m + e] - u[b + m + a] * v[b + e])
        return acc % p

    for a in range(r):
        for b in range(a, r):
            if ts(H[a], H[b]):
                raise ExportError(f"Rows {a},{b} not trace-symplectically orthogonal")
    wt = sum(1 for i in range(n) if any(w[2 * m * i + j] for j in range(2 * m)))
    if wt != d:
        raise ExportError(f"Witness weight {wt} != d_claimed {d}")
    if any(ts(row, w) for row in H):
        raise ExportError("Witness not in the trace-symplectic dual")
    in_span = len(rref_rank(Hr + [w], p)[1]) == r
    if k >= 1 and in_span:
        raise ExportError("Witness lies in the stabilizer (k >= 1)")
    if k == 0 and not in_span:
        raise ExportError("k = 0 witness must lie in the stabilizer")
    if info["d_actual"] is not None and int(info["d_actual"]) != d:
        raise ExportError("exact_checks.d_actual != d_claimed")


def magma_seq(vals: Sequence[int], per_line: int = 40) -> str:
    chunks = [", ".join(str(v) for v in vals[i:i + per_line]) for i in range(0, len(vals), per_line)]
    return ",\n    ".join(chunks)


def render_stabilizer_magma(entries: List[Tuple[str, str, Dict[str, Any]]]) -> str:
    L: List[str] = [
        "// Magma verification script for new stabilizer codes (codetables.de submission).",
        "// Author: Mehardeep Singh (Shri Chaitanaya Educational Institutions, Chandigarh) & Gurarpit Singh (VIPS IPU Delhi).",
        "// Layout: every F_q coordinate is expanded in the polynomial basis 1, a, ..., a^(m-1)",
        "// of F_q = F_p[t]/(f(t)); each qudit i occupies 2m consecutive columns (x_i | z_i).",
        "// Section A uses elementary linear algebra over F_p only.",
        "",
    ]
    for idx, (fname, digest, I) in enumerate(entries, start=1):
        p, m, n, k, d = I["p"], I["m"], I["n"], I["k"], I["d"]
        r, c = m * (n - k), 2 * n * m
        purity = {True: "pure", False: "impure"}.get(I["is_pure"], "purity unspecified")
        prev = (f"[{I['old_dL']}, {I['old_dU']}]" if I["old_dL"] is not None and I["old_dU"] is not None
                else "not recorded")
        L += [
            "// ---------------------------------------------------------------------------",
            f"// Code {idx}: [[{n}, {k}, {d}]]_{I['q']} ({purity}); previous table interval {prev}",
            f"// Certificate {fname}, SHA-256 {digest}",
            f"// Field polynomial f(t) coefficients (low degree first): {I['poly']}",
            "// ---------------------------------------------------------------------------",
            f"Fp := GF({p}); n := {n}; k := {k}; d := {d}; m := {m}; r := {r}; c := {c};",
            f"H := Matrix(Fp, r, c, [\n    {magma_seq([x for row in I['H'] for x in row])}\n]);",
            "assert Rank(H) eq r;",
            f"T := Matrix(Fp, m, m, [{', '.join(str(x) for row in I['trace_gram'] for x in row)}]);",
            "Om := ZeroMatrix(Fp, c, c);",
            "for i in [0..n-1] do",
            "    b := 2*m*i;",
            "    for a in [1..m] do",
            "        for e in [1..m] do",
            "            Om[b + a, b + m + e] := T[a, e];",
            "            Om[b + m + a, b + e] := -T[a, e];",
            "        end for;",
            "    end for;",
            "end for;",
            "assert IsZero(H * Om * Transpose(H));",
            f"w := Matrix(Fp, 1, c, [\n    {magma_seq(I['witness'])}\n]);",
            "assert IsZero(H * Om * Transpose(w));",
            ("assert Rank(VerticalJoin(H, w)) eq r + 1;  // witness is a logical operator"
             if k >= 1 else "assert Rank(VerticalJoin(H, w)) eq r;  // k = 0: witness lies in C"),
            "wt := 0;",
            "for i in [0..n-1] do",
            "    nz := false;",
            "    for j in [1..2*m] do",
            "        if w[1, 2*m*i + j] ne 0 then nz := true; end if;",
            "    end for;",
            "    if nz then wt +:= 1; end if;",
            "end for;",
            "assert wt eq d;  // certifies d(C) <= d",
            f'printf "Section A passed for [[%o, %o, %o]]_{I["q"]} ({fname})\\n", n, k, d;',
        ]
        if I["q"] == 2:
            gf4 = []
            for row in I["H"]:
                gf4.append([(row[2 * i], row[2 * i + 1]) for i in range(n)])
            enc = {(0, 0): "0", (1, 0): "1", (0, 1): "w", (1, 1): "w^2"}
            L += [
                "// Section B (optional, q = 2): minimum distance via Magma's QuantumCode, using",
                "// the trace-Hermitian GF(4) form with (x, z) -> x + w*z.",
                "// F4<w> := GF(4);",
                f"// G := Matrix(F4, {r}, {n}, [{', '.join(enc[e] for row in gf4 for e in row)}]);",
                "// S := AdditiveCode<F4, GF(2) | RowSequence(G)>;",
                "// Q := QuantumCode(S); assert MinimumWeight(Q) eq d;",
            ]
        else:
            L.append("// Section B: for q > 2, compute the minimum distance with the user's preferred Magma routine.")
        L.append("")
    return "\n".join(L)


# ---------------------------------------------------------------------------
# CWS certificates
# ---------------------------------------------------------------------------

def mirror_check_cws(cert: Dict[str, Any]) -> Dict[str, Any]:
    prm = cert["parameters"]
    n, K, d = int(prm["n"]), int(prm["K"]), int(prm["d_claimed"])
    G = [[int(x) % 2 for x in row] for row in cert["graph_adjacency"]]
    if len(G) != n or any(len(r) != n for r in G):
        raise ExportError("Adjacency matrix has wrong shape")
    if any(G[i][i] for i in range(n)) or any(G[i][j] != G[j][i] for i in range(n) for j in range(n)):
        raise ExportError("Adjacency matrix must be symmetric with zero diagonal")
    words = [tuple(int(b) % 2 for b in cw) for cw in cert["codewords"]]
    if len(words) != K or len(set(words)) != K:
        raise ExportError("Codeword list must contain K distinct words")
    toint = lambda v: sum(b << i for i, b in enumerate(v))
    W = [toint(c) for c in words]
    pair_sums = {a ^ b for a, b in combinations(W, 2)}
    rows = [toint(G[i]) for i in range(n)]
    for wgt in range(1, d):
        for supp in combinations(range(n), wgt):
            for choice in product((1, 2, 3), repeat=wgt):
                u = v = 0
                for pos, ch in zip(supp, choice):
                    if ch & 1:
                        u |= 1 << pos
                    if ch & 2:
                        v |= 1 << pos
                cl = v
                for i in range(n):
                    if (u >> i) & 1:
                        cl ^= rows[i]
                if cl == 0:
                    ref = bin(W[0] & u).count("1") & 1
                    if any((bin(x & u).count("1") & 1) != ref for x in W):
                        raise ExportError("Degenerate Knill-Laflamme condition violated")
                elif cl in pair_sums:
                    raise ExportError("Off-diagonal Knill-Laflamme condition violated")
    return {"n": n, "K": K, "d": d, "G": G, "words": words, "is_pure": prm.get("is_pure")}


def render_cws_magma(entries: List[Tuple[str, str, Dict[str, Any]]]) -> str:
    L = [
        "// Magma verification script for codeword-stabilized codes ((n, K, d))_2.",
        "// Author: Mehardeep Singh (Shri Chaitanaya Educational Institutions, Chandigarh) & Gurarpit Singh (VIPS IPU Delhi).",
        "// Checks the exact pure/degenerate Knill-Laflamme criterion over GF(2).",
        "",
        "VerifyCWS := procedure(n, K, d, Gseq, Words, label)",
        "    F2 := GF(2);",
        "    Gam := Matrix(F2, n, n, Gseq);",
        "    assert IsSymmetric(Gam);",
        "    for i in [1..n] do assert Gam[i, i] eq 0; end for;",
        "    C := [Vector(F2, c) : c in Words];",
        "    assert #C eq K and #SequenceToSet(C) eq K;",
        "    for wgt in [1..d-1] do",
        "        for S in Subsets({1..n}, wgt) do",
        "            idx := SetToSequence(S);",
        "            for mask in [0..3^wgt - 1] do",
        "                u := Vector(F2, [0 : i in [1..n]]);",
        "                v := Vector(F2, [0 : i in [1..n]]);",
        "                tmp := mask;",
        "                for pos in idx do",
        "                    ch := tmp mod 3; tmp := tmp div 3;",
        "                    if ch eq 0 then u[pos] := 1;",
        "                    elif ch eq 1 then v[pos] := 1;",
        "                    else u[pos] := 1; v[pos] := 1;",
        "                    end if;",
        "                end for;",
        "                cl := v + u * Gam;",
        "                if IsZero(cl) then",
        "                    ref := InnerProduct(C[1], u);",
        "                    for a in [2..K] do assert InnerProduct(C[a], u) eq ref; end for;",
        "                else",
        "                    for a in [1..K] do",
        "                        for b in [a+1..K] do assert C[a] + C[b] ne cl; end for;",
        "                    end for;",
        "                end if;",
        "            end for;",
        "        end for;",
        "    end for;",
        '    printf "Verified ((%o, %o, >= %o))_2 (%o)\\n", n, K, d, label;',
        "end procedure;",
        "",
    ]
    for idx, (fname, digest, I) in enumerate(entries, start=1):
        L += [
            f"// CWS code {idx}: (({I['n']}, {I['K']}, {I['d']}))_2; certificate {fname}, SHA-256 {digest}",
            f"G{idx} := [{', '.join(str(x) for row in I['G'] for x in row)}];",
            f"W{idx} := [",
            ",\n".join("    [" + ", ".join(map(str, w)) + "]" for w in I["words"]),
            "];",
            f'VerifyCWS({I["n"]}, {I["K"]}, {I["d"]}, G{idx}, W{idx}, "{fname}");',
            "",
        ]
    return "\n".join(L)


# ---------------------------------------------------------------------------
# Upper-bound certificates
# ---------------------------------------------------------------------------

def bound_params(cert: Dict[str, Any], fname: str) -> Dict[str, Any]:
    prm = dict(cert.get("problem", {}))
    prm.update(cert.get("parameters", {}))
    missing = [key for key in ("q", "n") if key not in prm]
    d = prm.get("d_ruled_out", prm.get("d"))
    if d is None:
        missing.append("d / d_ruled_out")
    if "k" not in prm and "K" not in prm and "K_target" not in prm:
        missing.append("k or K")
    if missing:
        raise ExportError(f"{fname}: missing explicit fields {missing}")
    out = {"q": int(prm["q"]), "n": int(prm["n"]), "d": int(d)}
    if "k" in prm:
        out["k"] = int(prm["k"])
    else:
        out["K"] = int(prm.get("K", prm.get("K_target")))
    out["attribution"] = prm.get("attribution")
    out["category"] = str(cert.get("category", prm.get("category", ""))).lower()
    out["is_errata"] = bool(prm.get("is_errata", False))
    return out


def is_reconciliation(bp: Dict[str, Any]) -> bool:
    if bp["is_errata"] or any(t in bp["category"] for t in ("errata", "sync", "patch", "reconcil")):
        return True
    if "k" in bp:
        tup = (bp["q"], bp["n"], bp["k"])
        return tup in HUBER_GRASSL_2020_Q5_SYNC or tup in Q2_SUBCODE_RECONCILIATION
    return False


def describe_bound(bp: Dict[str, Any]) -> Tuple[str, str, str]:
    q, n, d = bp["q"], bp["n"], bp["d"]
    if "k" in bp:
        return f"`[[{n}, {bp['k']}]]_{q}`", f"`[[{n}, {bp['k']}, {d}]]_{q}`", f"`d_U <= {d - 1}`"
    return f"`(({n}, K, {d}))_{q}`", f"`(({n}, {bp['K']}, {d}))_{q}`", f"`K_U <= {bp['K'] - 1}`"


def render_upper_bounds_md(primary, recon) -> str:
    L = [
        "# Certified Upper Bounds and Database Reconciliation Notes",
        "",
        "Author: Mehardeep Singh (Shri Chaitanaya Educational Institutions, Chandigarh) & Gurarpit Singh (VIPS IPU Delhi).",
        "Every entry is certified by an exact rational Farkas vector or by exact rational",
        "`Y = L D L^T` factorizations (`D >= 0` in Q) of all dual PSD blocks.",
        "",
        "## 1. New upper bounds",
        "",
    ]
    if not primary:
        L.append("None in this bundle.")
    else:
        L += ["| Cell | Excluded parameters | Implied bound | Method | Certificate | SHA-256 (prefix) |",
              "|---|---|---|---|---|---|"]
        for kind, fname, digest, bp in primary:
            cell, ruled, implied = describe_bound(bp)
            method = "rational Farkas (LP)" if kind in FARKAS_KINDS else "rational LDL^T (SDP)"
            L.append(f"| {cell} | {ruled} | {implied} | {method} | `{fname}` | `{digest[:16]}` |")
    L += ["", "## 2. Reconciliation with previously published results (not claimed as new)", ""]
    if not recon:
        L.append("None in this bundle.")
    else:
        L += ["| Cell | Bound | Attribution | Certificate | SHA-256 (prefix) |", "|---|---|---|---|---|"]
        for kind, fname, digest, bp in recon:
            cell, _ruled, implied = describe_bound(bp)
            attr = bp["attribution"]
            if not attr:
                tup = (bp["q"], bp["n"], bp.get("k"))
                attr = ("Huber and Grassl, Quantum 4 (2020) 284, arXiv:1907.07733"
                        if tup in HUBER_GRASSL_2020_Q5_SYNC else "subcode monotonicity d_U(n,k) <= d_U(n,k-1)")
            L.append(f"| {cell} | {implied} | {attr} | `{fname}` | `{digest[:16]}` |")
    L.append("")
    return "\n".join(L)


def render_eczoo_note(stab, cws, primary) -> str:
    L = [
        "# Error Correction Zoo update note",
        "",
        "Contributors: Mehardeep Singh (Shri Chaitanaya Educational Institutions, Chandigarh) & Gurarpit Singh (VIPS IPU Delhi).",
        "",
        "Relevant entries: `qubit_stabilizer`, `qudit_stabilizer`, `cws`, `quantum_mds`.",
        "",
    ]
    if stab:
        L.append("## New stabilizer codes")
        by_q: Dict[int, List[str]] = {}
        for _f, _h, I in stab:
            by_q.setdefault(I["q"], []).append(f"`[[{I['n']}, {I['k']}, {I['d']}]]_{I['q']}`")
        for q in sorted(by_q):
            L.append(f"- q = {q} ({len(by_q[q])}): " + ", ".join(by_q[q]))
        L.append("")
    if cws:
        L.append("## New codeword-stabilized codes")
        for fname, digest, I in cws:
            L.append(f"- `(({I['n']}, {I['K']}, {I['d']}))_2` (`{fname}`, SHA-256 `{digest[:16]}`)")
        L.append("")
    if primary:
        L.append("## New upper bounds")
        for kind, fname, digest, bp in primary:
            _cell, ruled, implied = describe_bound(bp)
            L.append(f"- Nonexistence of {ruled}, hence {implied} (`{fname}`, SHA-256 `{digest[:16]}`)")
        L.append("")
    if not (stab or cws or primary):
        L.append("No primary results in this bundle.")
    return "\n".join(L)


# ---------------------------------------------------------------------------
# Driver
# ---------------------------------------------------------------------------

def certificate_kind(cert: Dict[str, Any], fname: str) -> str:
    kind = str(cert.get("certificate_type", "")).lower()
    if not kind:
        if "stabilizer_matrix" in cert or "stabilizer_matrix_fq" in cert:
            kind = "stabilizer"
        elif "graph_adjacency" in cert:
            kind = "cws"
        elif "dual_u" in cert:
            kind = "farkas"
        elif "ldlt_blocks" in cert:
            kind = "sdp"
    if kind in ("stabilizer", "cws") or kind in FARKAS_KINDS or kind in SDP_KINDS:
        return kind
    raise ExportError(f"{fname}: unknown certificate_type {kind!r}")


def export_submission_bundle(cert_dir: Path, out_dir: Path, strict_sha256: bool = False) -> Dict[str, Any]:
    if not cert_dir.is_dir():
        raise ExportError(f"Certificate directory {cert_dir} does not exist")
    files = sorted(p for p in cert_dir.glob("*.json") if p.is_file())
    if not files:
        return {"status": "empty", "promoted_count": 0,
                "message": f"0 promoted certificates in {cert_dir}; nothing exported."}
    sums = load_sha256sums(cert_dir)
    if strict_sha256 and not sums:
        raise ExportError("SHA256SUMS.txt missing or empty under --strict-sha256")

    stab, cws, primary, recon, records = [], [], [], [], []
    for path in files:
        digest = sha256_file(path)
        expected = sums.get(path.name)
        if expected is None and strict_sha256:
            raise ExportError(f"{path.name} not listed in SHA256SUMS.txt")
        if expected is not None and expected != digest:
            raise ExportError(f"SHA-256 mismatch for {path.name}")
        cert = json.loads(path.read_text(encoding="utf-8"))
        kind = certificate_kind(cert, path.name)
        if kind == "stabilizer":
            info = decode_stabilizer(cert)
            mirror_check_stabilizer(info)
            stab.append((path.name, digest, info))
            records.append({"file": path.name, "sha256": digest, "kind": kind, "q": info["q"],
                            "n": info["n"], "k": info["k"], "d": info["d"], "is_pure": info["is_pure"],
                            "mirror_checks": "rank, trace-symplectic orthogonality, witness"})
        elif kind == "cws":
            info = mirror_check_cws(cert)
            cws.append((path.name, digest, info))
            records.append({"file": path.name, "sha256": digest, "kind": kind, "n": info["n"],
                            "K": info["K"], "d": info["d"], "mirror_checks": "exact Knill-Laflamme"})
        else:
            bp = bound_params(cert, path.name)
            target = recon if is_reconciliation(bp) else primary
            target.append((kind, path.name, digest, bp))
            records.append({"file": path.name, "sha256": digest, "kind": kind,
                            "reconciliation": target is recon,
                            **{k: v for k, v in bp.items() if k in ("q", "n", "k", "K", "d")}})

    out_dir.mkdir(parents=True, exist_ok=True)
    written: List[str] = []

    def emit(name: str, text: str) -> None:
        path = out_dir / name
        path.write_text(text if text.endswith("\n") else text + "\n", encoding="utf-8")
        written.append(str(path))

    if stab:
        emit("verify_stabilizer_codes.magma", render_stabilizer_magma(stab))
    if cws:
        emit("verify_cws_codes.magma", render_cws_magma(cws))
    if primary or recon:
        emit("upper_bounds_summary.md", render_upper_bounds_md(primary, recon))
    emit("eczoo_update_note.md", render_eczoo_note(stab, cws, primary))
    manifest = {
        "promoted_count": len(files), "stabilizer_count": len(stab), "cws_count": len(cws),
        "primary_upper_bound_count": len(primary), "reconciliation_count": len(recon),
        "written_files": written, "records": records,
    }
    emit("SUBMISSION_MANIFEST.json", json.dumps(manifest, indent=2))
    return manifest


# ---------------------------------------------------------------------------
# Self-test
# ---------------------------------------------------------------------------

def _five_qubit_cert() -> Dict[str, Any]:
    return {
        "certificate_type": "stabilizer",
        "matrix_format": "fp_xz_split",
        "parameters": {"q": 2, "p": 2, "m": 1, "n": 5, "k": 1, "d_claimed": 3, "is_pure": True},
        "field_spec": {"poly": [1, 1]},
        "stabilizer_matrix": [
            [1, 0, 0, 0, 1, 0, 1, 1, 0, 1],
            [0, 1, 0, 0, 0, 1, 0, 1, 1, 0],
            [0, 0, 1, 0, 0, 0, 1, 0, 1, 1],
            [0, 0, 0, 1, 1, 1, 1, 0, 1, 0],
        ],
        "exact_checks": {"d_perp": 3, "d_actual": 3, "witness_logical": [1, 1, 0, 1, 0, 1, 0, 0, 1, 0]},
    }


def run_self_test(repo_root: Path) -> None:
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        cdir, odir = t / "certificates", t / "out"
        (cdir / "staging").mkdir(parents=True)

        five = _five_qubit_cert()
        # Same binary generators read as an F_4-linear code in fq_xz_split format.
        q4 = copy.deepcopy(five)
        q4["parameters"].update({"q": 4, "p": 2, "m": 2})
        q4["field_spec"] = {"poly": [1, 1, 1]}
        q4["matrix_format"] = "fq_xz_split"
        q4["stabilizer_matrix_fq"] = q4.pop("stabilizer_matrix")
        q4["exact_checks"]["witness_logical"] = [1, 1, 0, 1, 0, 1, 0, 0, 1, 0]
        cws = {
            "certificate_type": "cws",
            "parameters": {"n": 5, "K": 2, "d_claimed": 3, "is_pure": True},
            "graph_adjacency": [[0, 1, 0, 0, 1], [1, 0, 1, 0, 0], [0, 1, 0, 1, 0],
                                [0, 0, 1, 0, 1], [1, 0, 0, 1, 0]],
            "codewords": [[0, 0, 0, 0, 0], [1, 1, 1, 1, 1]],
        }
        sdp = {"certificate_type": "sdp", "parameters": {"q": 2, "n": 17, "k": 3, "d_ruled_out": 6}}
        sync = {"certificate_type": "farkas", "category": "huber_grassl_2020_sync",
                "problem": {"q": 5, "n": 27, "k": 1, "d": 14}}
        files = {"stab_q2_n5_k1_d3.json": five, "stab_q4_n5_k1_d3.json": q4, "cws_n5_K2_d3.json": cws,
                 "sdp_fixture.json": sdp, "farkas_fixture.json": sync}
        for name, obj in files.items():
            (cdir / name).write_text(json.dumps(obj), encoding="utf-8")
        (cdir / "staging" / "stab_q4_n99_k1_d9.json").write_text("{}", encoding="utf-8")
        (cdir / "SHA256SUMS.txt").write_text(
            "".join(f"{sha256_file(cdir / n)}  {n}\n" for n in files), encoding="utf-8")

        res = export_submission_bundle(cdir, odir, strict_sha256=True)
        assert (res["stabilizer_count"], res["cws_count"]) == (2, 1), res
        assert (res["primary_upper_bound_count"], res["reconciliation_count"]) == (1, 1), res
        magma = (odir / "verify_stabilizer_codes.magma").read_text(encoding="utf-8")
        assert "n99" not in magma and "assert Rank(H) eq r;" in magma
        assert "T := Matrix(Fp, m, m, [0, 1, 1, 1]);" in magma, "GF(4) trace Gram matrix"
        ub = (odir / "upper_bounds_summary.md").read_text(encoding="utf-8")
        assert "`[[17, 3, 6]]_2`" in ub and "Huber and Grassl" in ub
        assert "[[27, 1" not in (odir / "eczoo_update_note.md").read_text(encoding="utf-8")

        # Tampering must be detected.
        (cdir / "cws_n5_K2_d3.json").write_text(json.dumps(cws) + " ", encoding="utf-8")
        try:
            export_submission_bundle(cdir, t / "out2", strict_sha256=True)
            raise AssertionError("SHA-256 tampering not detected")
        except ExportError:
            pass

        # Inconsistent certificates must be rejected.
        bad_cases = []
        b1 = _five_qubit_cert(); b1["stabilizer_matrix"][0][5] ^= 1; bad_cases.append(b1)       # breaks isotropy
        b2 = _five_qubit_cert(); b2["parameters"]["d_claimed"] = 4; bad_cases.append(b2)         # witness weight
        b3 = _five_qubit_cert(); b3["exact_checks"]["witness_logical"] = b3["stabilizer_matrix"][0]; bad_cases.append(b3)
        b4 = copy.deepcopy(cws); b4["codewords"] = [[0, 0, 0, 0, 0], [1, 1, 0, 0, 0]]; bad_cases.append(b4)
        for i, bad in enumerate(bad_cases):
            bdir = t / f"bad{i}"
            bdir.mkdir()
            (bdir / "x.json").write_text(json.dumps(bad), encoding="utf-8")
            try:
                export_submission_bundle(bdir, t / f"bad_out{i}")
                raise AssertionError(f"bad case {i} accepted")
            except ExportError:
                pass

        # Schema compatibility with the calibration certificates (exported to a scratch dir only).
        bench = repo_root / "compute" / "benchmarks"
        if bench.is_dir() and any(bench.glob("*.json")):
            res_b = export_submission_bundle(bench, t / "bench_out")
            total_b = (
                res_b["stabilizer_count"]
                + res_b["cws_count"]
                + res_b["primary_upper_bound_count"]
                + res_b["reconciliation_count"]
            )
            assert total_b == res_b["promoted_count"], res_b
            print(f"benchmark schema check: {res_b['stabilizer_count']} stabilizer + "
                  f"{res_b['cws_count']} CWS + {res_b['primary_upper_bound_count']} bound "
                  f"calibration certificates re-verified")
    print("SELF_TEST_OK")


def main() -> int:
    repo_root = Path(__file__).resolve().parents[2]
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--cert-dir", type=Path, default=repo_root / "certificates")
    ap.add_argument("--out-dir", type=Path, default=repo_root / "docs" / "codetables_submission")
    ap.add_argument("--strict-sha256", action="store_true")
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()
    if args.self_test:
        run_self_test(repo_root)
        return 0
    try:
        summary = export_submission_bundle(args.cert_dir, args.out_dir, strict_sha256=args.strict_sha256)
    except ExportError as exc:
        print(f"EXPORT ABORTED: {exc}", file=sys.stderr)
        return 2
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())

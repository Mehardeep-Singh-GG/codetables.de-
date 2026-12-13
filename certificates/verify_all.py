#!/usr/bin/env python3
"""Clean-Room Independent Zero-Shared-Code Verifier for QEC Certificates.

Zero imports from compute/. Independently verifies:
  1. SHA-256 manifest integrity (certificates/SHA256SUMS.txt)
  2. Non-overlap with audit/arxiv_2026_claimed_codes.json (+ propagation checks)
     and strict improvement over audit/codetables_q*.json & audit/huber_sdp.html
  3. Stabilizer code certificates: exact F_p irreducibility, rank, trace-symplectic
     commutativity, witness check, and clean-room C++20 verify_distance cross-check
  4. Non-additive CWS code certificates: exact integer/bitmask Knill-Laflamme
     across ALL Pauli errors 1 <= wt <= d-1 (pure & degenerate) + weight-d witness
  5. Exact fractions.Fraction Farkas LP / Split-LP dual certificates with
     independently reconstructed constraint matrices
  6. Exact fractions.Fraction Terwilliger SDP LDL^T dual certificates
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import os
import re
import shutil
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"
STAGING_DIR = CERT_DIR / "staging"
AUDIT_DIR = ROOT / "audit"
VERIFY_DIST_BIN = CERT_DIR / "verify_distance"
SHA_MANIFEST = CERT_DIR / "SHA256SUMS.txt"


# ---------------------------------------------------------------------------
# 1. Pure-Python Finite-Field & Combinatorial Primitives
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, math.isqrt(n) + 1):
        if n % d == 0:
            return False
    return True


def poly_trim(a: List[int], p: int) -> List[int]:
    r = [x % p for x in a]
    while r and r[-1] == 0:
        r.pop()
    return r


def poly_add(a: List[int], b: List[int], p: int) -> List[int]:
    L = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(L)]
    return poly_trim(out, p)


def poly_sub(a: List[int], b: List[int], p: int) -> List[int]:
    L = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(L)]
    return poly_trim(out, p)


def poly_mul(a: List[int], b: List[int], p: int) -> List[int]:
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            out[i + j] = (out[i + j] + ai * bj) % p
    return poly_trim(out, p)


def poly_mod(a: List[int], m: List[int], p: int) -> List[int]:
    a = poly_trim(a, p)
    m = poly_trim(m, p)
    dm = len(m) - 1
    inv_lc = pow(m[-1], p - 2, p)
    while len(a) - 1 >= dm:
        shift = len(a) - 1 - dm
        factor = (a[-1] * inv_lc) % p
        for i in range(dm + 1):
            a[i + shift] = (a[i + shift] - factor * m[i]) % p
        a = poly_trim(a, p)
    return a


def poly_gcd(a: List[int], b: List[int], p: int) -> List[int]:
    a, b = poly_trim(a, p), poly_trim(b, p)
    while b:
        a, b = b, poly_mod(a, b, p)
    if a:
        inv_lc = pow(a[-1], p - 2, p)
        a = [(x * inv_lc) % p for x in a]
    return a


def poly_pow_mod(base: List[int], exp: int, m: List[int], p: int) -> List[int]:
    res = [1]
    cur = poly_mod(base, m, p)
    while exp > 0:
        if exp & 1:
            res = poly_mod(poly_mul(res, cur, p), m, p)
        cur = poly_mod(poly_mul(cur, cur, p), m, p)
        exp >>= 1
    return res


def is_irreducible_fp(coeffs: List[int], p: int) -> bool:
    """Rabin irreducibility test for f(x) = sum coeffs[j] x^j over F_p."""
    f = poly_trim(coeffs, p)
    m = len(f) - 1
    if m <= 0:
        return False
    if m == 1:
        return True
    x_poly = [0, 1]
    # Prime divisors of m
    tmp = m
    primes = []
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            primes.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        primes.append(tmp)
    for q in primes:
        xp = poly_pow_mod(x_poly, p ** (m // q), f, p)
        if len(poly_gcd(f, poly_sub(xp, x_poly, p), p)) > 1:
            return False
    xpm = poly_pow_mod(x_poly, p ** m, f, p)
    return poly_sub(xpm, x_poly, p) == []


def trace_gram_matrix(p: int, m: int, f_coeffs: List[int]) -> List[List[int]]:
    """Compute T[a][b] = Tr_{F_q / F_p}(alpha^{a+b}) in power basis {1,...,alpha^{m-1}}."""
    f = poly_trim(f_coeffs, p)
    T = [[0] * m for _ in range(m)]
    for a in range(m):
        for b in range(m):
            u = [0] * (a + b + 1)
            u[a + b] = 1
            u = poly_mod(u, f, p)
            tr: List[int] = []
            cur = u
            for _ in range(m):
                tr = poly_add(tr, cur, p)
                cur = poly_pow_mod(cur, p, f, p)
            if len(tr) > 1:
                raise ValueError(f"Internal trace error: {tr}")
            T[a][b] = tr[0] if tr else 0
    return T


def rref_fp(mat: List[List[int]], p: int) -> Tuple[List[List[int]], List[int]]:
    """Exact Gaussian elimination over F_p. Returns (rref_matrix, pivot_cols)."""
    M = [[x % p for x in row] for row in mat]
    rows = len(M)
    cols = len(M[0]) if rows else 0
    pcols: List[int] = []
    r = 0
    for c in range(cols):
        if r >= rows:
            break
        piv = -1
        for i in range(r, rows):
            if M[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], p - 2, p)
        M[r] = [(x * inv) % p for x in M[r]]
        for i in range(rows):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [(M[i][j] - fac * M[r][j]) % p for j in range(cols)]
        pcols.append(c)
        r += 1
    return M[:r], pcols


def in_rowspan_fp(rref_rows: List[List[int]], pcols: List[int], v: List[int], p: int) -> bool:
    rem = [x % p for x in v]
    cols = len(rem)
    for row, pc in zip(rref_rows, pcols):
        if rem[pc] != 0:
            fac = rem[pc]
            for j in range(pc, cols):
                rem[j] = (rem[j] - fac * row[j]) % p
    return all(x == 0 for x in rem)


def krawtchouk(Q: int, n: int, j: int, i: int) -> int:
    """Exact integer Q-ary Krawtchouk polynomial K_j^{(Q)}(i; n)."""
    total = 0
    for r in range(min(j, i) + 1):
        if j - r <= n - i:
            term = ((-1) ** r) * ((Q - 1) ** (j - r)) * math.comb(i, r) * math.comb(n - i, j - r)
            total += term
    return total


# ---------------------------------------------------------------------------
# 2. Audit Baselines & Literature Overlap Checks
# ---------------------------------------------------------------------------

def load_codetables_cell(q: int, n: int, k: int) -> Optional[Dict[str, Any]]:
    path = AUDIT_DIR / f"codetables_q{q}.json"
    if not path.exists():
        return None
    with open(path) as f:
        data = json.load(f)
    for cell in data["cells"]:
        if cell["n"] == n and cell["k"] == k:
            return cell
    return None


def load_huber_sdp_bounds() -> Dict[Tuple[int, int], Tuple[int, int]]:
    path = AUDIT_DIR / "huber_sdp.html"
    if not path.exists():
        return {}
    html = path.read_text()
    # Parse table rows from huber_sdp.html
    bounds: Dict[Tuple[int, int], Tuple[int, int]] = {}
    rows = re.findall(r"<tr>(.*?)</tr>", html, flags=re.S)
    for row in rows[1:]:
        tds = re.findall(r"<td>(.*?)</td>", row, flags=re.S)
        if len(tds) < 8:
            continue
        n_m = re.search(r"(\d+)", tds[0])
        if not n_m:
            continue
        n = int(n_m.group(1))
        for d_idx, td in enumerate(tds[1:], start=2):
            clean = re.sub(r"<[^>]+>", "", td)
            clean = clean.replace("\\(", "").replace("\\)", "").replace("\\mathbf{", "").replace("}", "")
            clean = clean.replace("^\\alpha", "").replace("$2^\\alpha$", "2").strip()
            clean = re.sub(r"\([^)]*\)", "", clean).strip()
            nums = [int(x) for x in re.findall(r"\d+", clean)]
            if len(nums) == 1:
                bounds[(n, d_idx)] = (nums[0], nums[0])
            elif len(nums) >= 2:
                bounds[(n, d_idx)] = (nums[0], nums[1])
    return bounds


def check_arxiv_overlap(kind: str, q: int, n: int, k: int, d: int, is_errata: bool = False) -> Tuple[bool, str]:
    """Verify zero duplication against audit/arxiv_2026_claimed_codes.json (+ propagation)."""
    if is_errata:
        return True, "Exempt: marked database errata / Huber-Grassl sync"
    path = AUDIT_DIR / "arxiv_2026_claimed_codes.json"
    if not path.exists():
        return False, "Missing audit/arxiv_2026_claimed_codes.json"
    with open(path) as f:
        claimed = json.load(f)

    # Note: 2610.37894v1 lists OPEN targets (16,5,5) and (17,3,6) and (23,1,9) in Table II;
    # 2603.19901v1 lists ((17,6,5))_2 etc. (also includes known codes like (5,1,3)).
    # 2611.08744v2 covers q=2, 53 <= n <= 254, 5 <= d <= 13 (1,873 improved cells!).
    if kind == "stabilizer_constructive":
        if q == 2 and 53 <= n <= 254 and 5 <= d <= 13:
            return False, (
                f"OVERLAP RISK: q=2, n={n}, d={d} lies inside Marin Girard (arXiv:2611.08744v2) "
                f"53<=n<=254, 5<=d<=13 window; requires explicit non-inclusion check against Girard's 1,873 cells."
            )
        binary_default_papers = {"2610.36700v1", "2611.08744v2", "2610.24025v1", "2603.19901v1", "2610.37894v1"}
        constructive_papers = ["2412.13613v3", "2606.14253v1", "2610.36700v1", "2610.24025v1"]
        for pid in constructive_papers:
            for c in claimed.get(pid, {}).get("codes", []):
                cn, ck, cd, cq = c
                if cq == 0:
                    if pid not in binary_default_papers or q != 2:
                        continue
                elif cq != q:
                    continue
                # Direct match
                if cn == n and ck == k and cd >= d:
                    return False, f"OVERLAP: {pid} directly claims [[{cn},{ck},{cd}]]_{q}"
                # Subcode + lengthening propagation (k >= 1 when lengthening, or k >= 2 / pure subcode)
                if cn <= n and ck >= k and cd >= d and (ck >= 2 or ck == k):
                    return False, f"OVERLAP (subcode/lengthening): {pid} [[{cn},{ck},{cd}]]_{q} => [[{n},{k},>={d}]]_{q}"
                # Conservative pure-puncturing check (flag warning if parent has >= needed params)
                t = cn - n
                if t > 0 and ck + t >= k and cd - t >= d:
                    return False, f"OVERLAP RISK (puncturing): {pid} [[{cn},{ck},{cd}]]_{q} could puncture to [[{n},{k},>={d}]]_{q} if pure"
    elif kind == "upper_bound":
        # Check already-proved nonexistence claims in 2610.37894v1 & 2603.19901v1:
        already_proved_nonexistent = {
            (2, 14, 3, 5), (2, 17, 6, 5), (3, 11, 3, 5), (3, 11, 5, 4),
            (2, 13, 0, 6), (2, 19, 0, 8), (2, 10, 2, 4), (2, 8, 3, 3),
        }
        if (q, n, k, d) in already_proved_nonexistent:
            return False, f"OVERLAP: [[{n},{k},{d}]]_{q} already proved nonexistent in 2026 literature"
    return True, "Zero overlap with 2024-2026 arXiv claims"


# ---------------------------------------------------------------------------
# 3. Stabilizer Code Certificate Verifier
# ---------------------------------------------------------------------------

def _expand_fq_element(val: Any, p: int, m: int) -> List[int]:
    """Decode an element of F_{p^m} either as [c_0,...,c_{m-1}] or int 0..p^m-1."""
    if isinstance(val, list):
        if len(val) != m:
            raise ValueError(f"Expected length-{m} F_p vector, got {val}")
        return [int(x) % p for x in val]
    if isinstance(val, int):
        out = []
        tmp = val
        for _ in range(m):
            out.append(tmp % p)
            tmp //= p
        if tmp != 0:
            raise ValueError(f"F_q element {val} out of range for p={p}, m={m}")
        return out
    raise ValueError(f"Unsupported F_q element format: {val}")


def _mul_alpha_vec(coeffs: List[int], f_poly: List[int], p: int) -> List[int]:
    """Multiply element sum c_j alpha^j by alpha mod f(alpha)."""
    m = len(f_poly) - 1
    shifted = [0] + coeffs
    if len(shifted) > m:
        top = shifted[m]
        res = [((shifted[j] if j < len(shifted) else 0) - top * f_poly[j]) % p for j in range(m)]
        return res
    return shifted + [0] * (m - len(shifted))


def decode_stabilizer_matrix(cert: Dict[str, Any], p: int, m: int, n: int, k: int) -> Tuple[List[List[int]], Optional[List[int]]]:
    """Return (H_interleaved, witness_interleaved) over F_p of width 2*n*m.

    Supports:
      - format='fp_interleaved': r x (2*n*m) rows ordered (x_{0,0..m-1}, z_{0,0..m-1}, ...)
      - format='fp_xz_split' (default when stabilizer_matrix_fp is r x 2*n*m): [X_block | Z_block]
      - format='fq_xz_split' (stabilizer_matrix_fq is (n-k) x 2*n over F_q): expands by 1..alpha^{m-1}
      - X_rows / Z_rows explicit split arrays (each r x (n*m) or (n-k) x n)
    """
    f_poly = poly_trim(cert["field_spec"]["poly"], p)
    expected_r = m * (n - k)

    def split_xz_to_interleaved(row_xz: List[int]) -> List[int]:
        if len(row_xz) != 2 * n * m:
            raise ValueError(f"Expected width {2*n*m}, got {len(row_xz)}")
        out = []
        for i in range(n):
            out.extend(row_xz[i * m:(i + 1) * m])
            out.extend(row_xz[n * m + i * m:n * m + (i + 1) * m])
        return out

    fmt = cert.get("matrix_format", "fp_xz_split")
    H: List[List[int]] = []

    if "stabilizer_matrix_fq" in cert or fmt == "fq_xz_split":
        raw_fq = cert["stabilizer_matrix_fq"] if "stabilizer_matrix_fq" in cert else cert["stabilizer_matrix"]
        if len(raw_fq) != n - k:
            raise ValueError(f"Expected {n-k} F_q-rows, got {len(raw_fq)}")
        for rvec in raw_fq:
            if len(rvec) != 2 * n:
                raise ValueError(f"Expected {2*n} F_q cols, got {len(rvec)}")
            elems = [_expand_fq_element(v, p, m) for v in rvec]
            for s in range(m):
                row_int: List[int] = []
                for i in range(n):
                    row_int.extend(elems[i])
                    row_int.extend(elems[n + i])
                H.append(row_int)
                if s + 1 < m:
                    elems = [_mul_alpha_vec(e, f_poly, p) for e in elems]
    elif "stabilizer_matrix" in cert:
        raw = cert["stabilizer_matrix"]
        if len(raw) != expected_r:
            raise ValueError(f"Expected {expected_r} F_p-rows, got {len(raw)}")
        for row in raw:
            if fmt == "fp_interleaved":
                if len(row) != 2 * n * m:
                    raise ValueError(f"Expected width {2*n*m}, got {len(row)}")
                H.append([int(x) % p for x in row])
            elif fmt == "fp_xz_split":
                H.append(split_xz_to_interleaved([int(x) % p for x in row]))
            else:
                raise ValueError(f"Unknown matrix_format: {fmt}")
    else:
        raise ValueError("Missing stabilizer_matrix or stabilizer_matrix_fq")

    wit_int: Optional[List[int]] = None
    wit_raw = cert.get("exact_checks", {}).get("witness_logical")
    if wit_raw is not None:
        if isinstance(wit_raw, dict) and "x" in wit_raw and "z" in wit_raw:
            wx = []
            wz = []
            for vx, vz in zip(wit_raw["x"], wit_raw["z"]):
                wx.extend(_expand_fq_element(vx, p, m))
                wz.extend(_expand_fq_element(vz, p, m))
            wit_int = split_xz_to_interleaved(wx + wz)
        elif isinstance(wit_raw, list):
            if len(wit_raw) == 2 * n * m:
                if fmt == "fp_interleaved":
                    wit_int = [int(x) % p for x in wit_raw]
                else:
                    wit_int = split_xz_to_interleaved([int(x) % p for x in wit_raw])
            elif len(wit_raw) == 2 * n and m > 1:
                elems = [_expand_fq_element(v, p, m) for v in wit_raw]
                wit_int = []
                for i in range(n):
                    wit_int.extend(elems[i])
                    wit_int.extend(elems[n + i])
            else:
                raise ValueError(f"Invalid witness length {len(wit_raw)}")
        else:
            raise ValueError("Invalid witness_logical format")

    return H, wit_int


def verify_stabilizer_cert(cert: Dict[str, Any], allow_baseline_tie: bool = False) -> Tuple[bool, str]:
    params = cert["parameters"]
    q = int(params["q"])
    p = int(params["p"])
    m = int(params["m"])
    n = int(params["n"])
    k = int(params["k"])
    d = int(params["d_claimed"])
    is_pure = bool(params["is_pure"])
    is_errata = bool(params.get("is_errata", False))

    if not is_prime(p) or m < 1 or p ** m != q:
        return False, f"Invalid field parameters q={q}, p={p}, m={m}"
    f_poly = poly_trim(cert["field_spec"]["poly"], p)
    if len(f_poly) - 1 != m or not is_irreducible_fp(f_poly, p):
        return False, f"Field polynomial {f_poly} is not irreducible of degree {m} over F_{p}"

    cell = load_codetables_cell(q, n, k)
    if cell is not None and not allow_baseline_tie:
        if d > cell["dU"]:
            return False, f"IMPOSSIBLE CLAIM: d={d} exceeds codetables dU={cell['dU']} for [[{n},{k}]]_{q}"
        if not (d > cell["dL"] or (cell.get("missing_construction") and d == cell["dL"])):
            return False, f"NOT AN IMPROVEMENT: d={d} <= codetables dL={cell['dL']} for [[{n},{k}]]_{q}"

    # Overlap check (exempt calibration sanity runs on already-known codetables baseline codes)
    if not (allow_baseline_tie and cell is not None and d <= cell["dL"]):
        ok_ov, msg_ov = check_arxiv_overlap("stabilizer_constructive", q, n, k, d, is_errata=is_errata)
        if not ok_ov:
            return False, msg_ov

    # Decode matrix and witness
    H, wit = decode_stabilizer_matrix(cert, p, m, n, k)
    r = m * (n - k)
    cols = 2 * n * m

    # Independent pure-Python rank check
    H_rref, H_pcols = rref_fp(H, p)
    if len(H_pcols) != r:
        return False, f"Rank mismatch: got {len(H_pcols)}, expected {r}"

    # Independent pure-Python trace-symplectic orthogonality check
    T = trace_gram_matrix(p, m, f_poly)
    H_eff = [[0] * cols for _ in range(r)]
    for row in range(r):
        for i in range(n):
            base = i * 2 * m
            for b in range(m):
                sx = sum(H[row][base + a] * T[a][b] for a in range(m)) % p
                sz = sum(H[row][base + m + a] * T[a][b] for a in range(m)) % p
                H_eff[row][base + b] = (-sz) % p
                H_eff[row][base + m + b] = sx % p

    for a in range(r):
        for b in range(a, r):
            dot = sum(H_eff[a][c] * H[b][c] for c in range(cols)) % p
            if dot != 0:
                return False, f"Non-commuting stabilizer rows ({a}, {b})"

    # Witness check in pure Python
    if wit is None:
        return False, "Missing exact_checks.witness_logical"
    wt_w = sum(1 for i in range(n) if any(wit[i * 2 * m + j] != 0 for j in range(2 * m)))
    if wt_w != d:
        return False, f"Witness weight {wt_w} != d_claimed {d}"
    if any(sum(H_eff[row][c] * wit[c] for c in range(cols)) % p != 0 for row in range(r)):
        return False, "Witness not in C^perp_ts"
    wit_in_C = in_rowspan_fp(H_rref, H_pcols, wit, p)
    if k >= 1 and wit_in_C:
        return False, "Witness lies in stabilizer C (not logical)"
    if k == 0 and not wit_in_C:
        return False, "k=0 witness does not lie in C"

    # Clean-room C++20 distance verification
    if not VERIFY_DIST_BIN.exists():
        return False, f"Missing compiled C++ binary {VERIFY_DIST_BIN}"
    lines = [f"{p} {m} {n} {k} {d} {r}", " ".join(map(str, f_poly))]
    for row in H:
        lines.append(" ".join(map(str, row)))
    lines.append("1")
    lines.append(" ".join(map(str, wit)))
    inp_str = "\n".join(lines) + "\n"

    proc = subprocess.run([str(VERIFY_DIST_BIN), "/dev/stdin", "2"], input=inp_str, text=True, capture_output=True)
    if proc.returncode != 0:
        return False, f"verify_distance failed (rc={proc.returncode}): {proc.stderr.strip()}"

    out = proc.stdout.strip()
    m_pure = re.search(r"pure=(\d+)", out)
    m_dp = re.search(r"d_perp=(\d+)", out)
    if not m_pure or not m_dp:
        return False, f"Unexpected verify_distance output: {out}"
    actual_pure = (int(m_pure.group(1)) == 1)
    actual_dperp = int(m_dp.group(1))
    if actual_pure != is_pure:
        return False, f"Purity mismatch: cert is_pure={is_pure}, verified pure={actual_pure} (d_perp={actual_dperp})"
    cert_dperp = cert.get("exact_checks", {}).get("d_perp")
    if cert_dperp is not None and int(cert_dperp) != actual_dperp:
        return False, f"d_perp mismatch: cert={cert_dperp}, verified={actual_dperp}"

    return True, f"PASS [[{n},{k},{d}]]_{q} (d_perp={actual_dperp}, pure={actual_pure}; {out})"


# ---------------------------------------------------------------------------
# 4. Non-Additive CWS Code Certificate Verifier (Exact Integer Bitmasks)
# ---------------------------------------------------------------------------

def verify_cws_cert(cert: Dict[str, Any], allow_baseline_tie: bool = False) -> Tuple[bool, str]:
    params = cert["parameters"]
    n = int(params["n"])
    K = int(params["K"])
    d = int(params["d_claimed"])
    is_pure = bool(params.get("is_pure", True))

    bounds = load_huber_sdp_bounds()
    if not allow_baseline_tie and (n, d) in bounds:
        kL, kU = bounds[(n, d)]
        if K > kU:
            return False, f"IMPOSSIBLE CLAIM: (({n},{K},{d}))_2 exceeds Huber SDP upper bound {kU}"
        if K <= kL:
            return False, f"NOT AN IMPROVEMENT: (({n},{K},{d}))_2 <= Huber current lower bound {kL}"

    adj = cert["graph_adjacency"]
    if len(adj) != n or any(len(row) != n for row in adj):
        return False, "Invalid graph_adjacency dimensions"
    for i in range(n):
        if adj[i][i] != 0:
            return False, f"Nonzero diagonal at ({i},{i})"
        for j in range(n):
            if adj[i][j] not in (0, 1) or adj[i][j] != adj[j][i]:
                return False, f"Asymmetric or nonbinary adjacency at ({i},{j})"

    # Encode adjacency columns as n-bit integers: gamma_col[j] has bit i = adj[i][j]
    gamma_rows = [sum((adj[i][j] << j) for j in range(n)) for i in range(n)]

    raw_cw = cert["codewords"]
    if len(raw_cw) != K:
        return False, f"Expected {K} codewords, got {len(raw_cw)}"
    cw_ints: List[int] = []
    for c in raw_cw:
        if len(c) != n or any(b not in (0, 1) for b in c):
            return False, f"Invalid binary codeword {c}"
        cw_ints.append(sum((c[j] << j) for j in range(n)))
    cw_set = set(cw_ints)
    if len(cw_set) != K:
        return False, "Duplicate codewords in CWS code"

    # Enumerate ALL Pauli errors E = X^u Z^v with 1 <= wt(u|v) <= d-1
    # Note: for each bit i in support S (|S| = w), (x_i, z_i) in {(1,0), (0,1), (1,1)}
    pauli_count = 0
    detected_degenerate = False
    for w in range(1, d):
        for supp in itertools.combinations(range(n), w):
            for choices in itertools.product((1, 2, 3), repeat=w):
                pauli_count += 1
                u = 0
                v = 0
                for pos, ch in zip(supp, choices):
                    if ch & 1:
                        u |= (1 << pos)
                    if ch & 2:
                        v |= (1 << pos)
                # Cl_G(E) = v ^ Gamma * u
                e = v
                uu = u
                while uu:
                    lsb = uu & -uu
                    bit = lsb.bit_length() - 1
                    e ^= gamma_rows[bit]
                    uu ^= lsb
                if e != 0:
                    # Off-diagonal: c_a ^ c_b != e <=> (c_a ^ e) not in cw_set
                    for c in cw_ints:
                        if (c ^ e) in cw_set:
                            return False, f"Knill-Laflamme OFF-DIAG failure at weight {w}: u={u}, v={v}, e={e}"
                else:
                    detected_degenerate = True
                    # Diagonal: (-1)^(c_a . u) must be constant across all c_a in C
                    first_par = (cw_ints[0] & u).bit_count() & 1
                    for c in cw_ints[1:]:
                        if ((c & u).bit_count() & 1) != first_par:
                            return False, f"Knill-Laflamme DIAG failure at weight {w}: u={u}, v={v}"

    if is_pure and detected_degenerate:
        return False, "Purity mismatch: certificate claims pure=True, but Cl_G(E)=0 occurred for weight < d"

    # Verify weight-d witness
    wit = cert.get("knill_laflamme_audit", {}).get("witness_error")
    if wit is None:
        return False, "Missing witness_error for distance exactness"
    wu = sum((b << j) for j, b in enumerate(wit["u"]))
    wv = sum((b << j) for j, b in enumerate(wit["v"]))
    if (wu | wv).bit_count() != d:
        return False, f"CWS witness weight {(wu | wv).bit_count()} != {d}"
    we = wv
    uu = wu
    while uu:
        lsb = uu & -uu
        we ^= gamma_rows[lsb.bit_length() - 1]
        uu ^= lsb
    if we != 0:
        if not any((c ^ we) in cw_set for c in cw_ints):
            return False, "CWS witness error is actually detected (off-diagonal satisfied)!"
    else:
        pars = {(c & wu).bit_count() & 1 for c in cw_ints}
        if len(pars) < 2:
            return False, "CWS witness error is actually detected (diagonal constant)!"

    return True, f"PASS CWS (({n},{K},{d}))_2 (checked {pauli_count} Paulis, pure={not detected_degenerate})"


# ---------------------------------------------------------------------------
# 5. Exact Rational Farkas Dual Verifier (Independently Reconstructed Matrices)
# ---------------------------------------------------------------------------

def parse_frac(obj: Any) -> Fraction:
    if isinstance(obj, str):
        return Fraction(obj)
    if isinstance(obj, int):
        return Fraction(obj, 1)
    if isinstance(obj, dict) and "num" in obj and "den" in obj:
        return Fraction(int(obj["num"]), int(obj["den"]))
    raise ValueError(f"Cannot parse exact Fraction from {obj}")


def parse_dual_val(obj: Any) -> Fraction:
    if isinstance(obj, dict):
        if "num" in obj and "den" in obj:
            return Fraction(int(obj["num"]), int(obj["den"]))
        if "val" in obj:
            return parse_frac(obj["val"])
        if "u" in obj:
            return parse_frac(obj["u"])
    return parse_frac(obj)


def _eval_sparse_farkas(
    row_resolver: Any,
    dual_entries: List[Dict[str, Any]],
    prob_id: str = "",
) -> Tuple[bool, str]:
    """Verify exact Fraction Farkas certificate against reconstructed sparse rows.

    Rows have format row_id -> (row_type 'eq'|'ge', {col_idx: Fraction}),
    where col_idx == 0 is the constant term 1, and col_idx >= 1 are non-negative
    variables x_c >= 0. Constraint semantics: sum_c coeff[c] * x_c == 0 ('eq')
    or >= 0 ('ge'). A valid refutation satisfies u_r >= 0 for 'ge' rows,
    comb[0] < 0, and comb[c] <= 0 for all active columns c >= 1.
    """
    comb: Dict[int, Fraction] = {}
    for entry in dual_entries:
        rid = entry["row_id"]
        rtype = entry["row_type"]
        u_val = parse_dual_val(entry)
        res = row_resolver(rid)
        if res is None:
            return False, f"Unknown constraint row_id '{rid}'"
        exp_rtype, row_dict = res
        if rtype != exp_rtype:
            return False, f"Row '{rid}' type mismatch: cert={rtype}, expected={exp_rtype}"
        if rtype == "ge" and u_val < 0:
            return False, f"Negative dual multiplier u={u_val} on inequality row '{rid}'"
        if u_val == 0:
            continue
        for col, coef in row_dict.items():
            nv = comb.get(col, Fraction(0)) + u_val * coef
            if nv == 0:
                comb.pop(col, None)
            else:
                comb[col] = nv

    const_val = comb.get(0, Fraction(0))
    if const_val >= 0:
        return False, f"Farkas failed: constant term comb[0]={const_val} >= 0 (must be < 0)"
    for col, val in sorted(comb.items()):
        if col >= 1 and val > 0:
            return False, f"Farkas failed: active column col={col} has coeff={val} > 0 (must be <= 0)"
    return True, f"PASS Farkas ({prob_id}, comb[0]={const_val}, {len(dual_entries)} dual rows)"


def _infer_verified_zero_A(prob: Dict[str, Any], allow_sub_cuts: bool = True) -> Tuple[bool, Any]:
    """Determine provably zero weight-enumerator indices in 1..n (no unproven cuts)."""
    q = int(prob["q"])
    n = int(prob["n"])
    k = int(prob["k"])
    d = int(prob["d"])
    code_type = prob.get("code_type", "general")
    zero_vars: set[int] = set()

    is_pure = (k == 0) or (code_type in ("pure", "type1_pure", "type2_pure", "qmds")) or bool(prob.get("pure", False))
    if is_pure:
        for w in range(1, d):
            zero_vars.add(w)
    if q == 2 and (code_type in ("type2", "type2_pure", "case2", "case3") or prob.get("global_case") in (2, 3)):
        for w in range(1, n + 1, 2):
            zero_vars.add(w)

    req_zeros = [int(w) for w in prob.get("zero_A_indices", [])]
    sub_cuts = prob.get("sub_farkas_cuts", {})
    for w in req_zeros:
        if w in zero_vars:
            continue
        if w < 1 or w > n:
            return False, f"Invalid zero_A_indices weight {w}"
        if w == 1:
            cell = load_codetables_cell(q, n - 1, k)
            if cell is not None and int(cell["dU"]) < d:
                zero_vars.add(1)
                continue
        if allow_sub_cuts and str(w) in sub_cuts:
            sub_cert = sub_cuts[str(w)]
            sub_prob = dict(sub_cert.get("problem", {}))
            if (int(sub_prob.get("q", -1)), int(sub_prob.get("n", -1)),
                int(sub_prob.get("k", -1)), int(sub_prob.get("d", -1))) != (q, n, k, d):
                return False, f"sub_farkas_cuts[{w}] problem mismatch"
            if int(sub_prob.get("force_a_ge1_weight", -1)) != w:
                return False, f"sub_farkas_cuts[{w}] must enforce A_{w} >= 1"
            ok_sub, msg_sub = verify_farkas_cert(sub_cert, allow_baseline_tie=True)
            if not ok_sub:
                return False, f"sub_farkas_cuts[{w}] failed: {msg_sub}"
            zero_vars.add(w)
            continue
        return False, f"Unproven zero_A_indices weight A_{w} = 0 (missing codetables or sub_farkas_cuts[{w}])"

    return True, (zero_vars, is_pure)


def _validate_nonzero_A_assumptions(
    zero_vars: set[int],
    fixed_A: Optional[List[int]],
    u: Optional[int] = None,
    force_ge1_w: Optional[Any] = None,
) -> Optional[str]:
    """Reject vacuous contradictions where A_u >= 1 or A_fw >= 1 conflicts with A_w = 0."""
    if u is not None:
        if fixed_A is not None and int(fixed_A[u]) <= 0:
            return f"Invalid split weight u={u}: fixed_A[{u}]={fixed_A[u]} <= 0, no reference stabilizer of weight u exists"
        if u in zero_vars:
            return f"Invalid split weight u={u}: A_{u} = 0 is in zero_vars, no reference stabilizer of weight u exists"
    if force_ge1_w is not None:
        fw = int(force_ge1_w)
        if fixed_A is not None and (fw < 0 or fw >= len(fixed_A) or int(fixed_A[fw]) <= 0):
            return f"Invalid force_a_ge1_weight={fw}: conflicts with fixed_A"
        if fw in zero_vars:
            return f"Invalid force_a_ge1_weight={fw}: conflicts with zero_vars (A_{fw} = 0)"
    return None


def _q2_binary_case_constants(n: int, k: int, case: int) -> Tuple[int, int]:
    """Return (sigma0 = sum_{even} A, tau0 = sum_{even} B) for binary stabilizer Cases 1, 2, 3."""
    if case == 1:
        return 1 << (n - k - 1), 1 << (n + k - 1)
    if case == 2:
        return 1 << (n - k), (1 << (n - k - 1)) * ((1 << (2 * k)) + (1 << k))
    if case == 3:
        return 1 << (n - k), (1 << (n - k - 1)) * ((1 << (2 * k)) - (1 << k))
    raise ValueError(f"Invalid binary global_case {case}")


def build_macwilliams_shadow_resolver(prob: Dict[str, Any]) -> Tuple[Any, Dict[str, Any]]:
    """Independently build exact Fraction sparse constraint resolver for MacWilliams + Shadow LP."""
    q = int(prob["q"])
    n = int(prob["n"])
    k = int(prob["k"])
    d = int(prob["d"])
    code_type = prob.get("code_type", "general")
    fixed_A = prob.get("fixed_A")
    force_ge1_w = prob.get("force_a_ge1_weight")

    ok_z, z_info = _infer_verified_zero_A(prob, allow_sub_cuts=(force_ge1_w is None))
    if not ok_z:
        raise ValueError(z_info)
    zero_vars, _ = z_info

    if fixed_A is not None:
        if len(fixed_A) != n + 1 or int(fixed_A[0]) != 1:
            raise ValueError("Invalid fixed_A")
    nz_err = _validate_nonzero_A_assumptions(zero_vars, fixed_A, u=None, force_ge1_w=force_ge1_w)
    if nz_err is not None:
        raise ValueError(nz_err)
    active = [i for i in range(1, n + 1) if i not in zero_vars] if fixed_A is None else []
    a_col = {w: idx + 1 for idx, w in enumerate(active)}

    Q = q * q
    Knorm = Fraction(1, q ** (n - k))

    def pack_A_row(full_coeffs: List[Fraction]) -> Dict[int, Fraction]:
        out: Dict[int, Fraction] = {}
        if fixed_A is not None:
            val = sum(full_coeffs[i] * Fraction(int(fixed_A[i])) for i in range(n + 1))
            if val != 0:
                out[0] = val
            return out
        if full_coeffs[0] != 0:
            out[0] = full_coeffs[0]
        for w, col in a_col.items():
            if full_coeffs[w] != 0:
                out[col] = full_coeffs[w]
        return out

    rows: Dict[str, Tuple[str, Dict[int, Fraction]]] = {}
    rows["norm"] = ("eq", pack_A_row([Fraction(1 - q ** (n - k))] + [Fraction(1)] * n))

    for j in range(1, n + 1):
        row = [Knorm * krawtchouk(Q, n, j, i) for i in range(n + 1)]
        row[j] -= 1
        rtype = "eq" if j < d else "ge"
        rows[f"mw_{j}"] = (rtype, pack_A_row(row))

    for j in range(n + 1):
        row = [Knorm * Fraction((-1) ** i, (q - 1) ** i) * krawtchouk(Q, n, j, i) for i in range(n + 1)]
        rows[f"shadow_{j}"] = ("ge", pack_A_row(row))

    if q == 2 and (code_type in ("type1", "type1_pure") or prob.get("global_case") == 1):
        t1_row = [Fraction(1 - (1 << (n - k - 1)))] + [Fraction(1 if i % 2 == 0 else 0) for i in range(1, n + 1)]
        rows["type1_even_sum"] = ("eq", pack_A_row(t1_row))
        sigma0, tau0 = _q2_binary_case_constants(n, k, 1)
        b_even_row = [Fraction(-tau0)] + [Fraction(0)] * n
        for j in range(0, n + 1, 2):
            for i in range(n + 1):
                b_even_row[i] += Knorm * krawtchouk(Q, n, j, i)
        rows["type1_even_B"] = ("eq", pack_A_row(b_even_row))

    if q == 2 and k == 0 and code_type in ("type1", "type1_pure"):
        for j in range(n + 1):
            if j % 2 != n % 2:
                row = [Knorm * Fraction((-1) ** i) * krawtchouk(Q, n, j, i) for i in range(n + 1)]
                rows[f"shadow_parity_{j}"] = ("eq", pack_A_row(row))

    if force_ge1_w is not None:
        fw = int(force_ge1_w)
        r = [Fraction(0)] * (n + 1)
        r[0] = Fraction(-1)
        if fw == 0:
            r[0] = Fraction(0)
        else:
            r[fw] = Fraction(1)
        rows[f"a_ge1_{fw}"] = ("ge", pack_A_row(r))

    return (lambda rid: rows.get(rid)), {"active_A": active}


def _hxrx_states_and_matrix(q: int, u: int) -> Tuple[List[Any], List[Any], Dict[Any, int], Any]:
    """Build ordered commuting states/orbits, non-commuting states, and exact M_{R_X} in Z."""
    if q == 2:
        M1 = [[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]]
        all_s = [(j1, l2, l3)
                 for j1 in range(u + 1)
                 for l2 in range(u - j1 + 1)
                 for l3 in range(u - j1 - l2 + 1)]
        comm = [s for s in all_s if (s[1] + s[2]) % 2 == 0]
        noncomm = [s for s in all_s if (s[1] + s[2]) % 2 == 1]
        comm_info = [(s, "_".join(map(str, s)), sum(s), 1, (u - sum(s), s[2], s[1])) for s in comm]
    elif q == 4:
        # Exact M_1^{(4)} summing output cell v' in c_out against input s_in in c_in (row 0 all 1s)
        M1 = [
            [1, 1, 1, 1, 1, 1, 1],
            [1, 1, 1, 1, 1, -1, -1],
            [1, 1, 1, 1, -1, -1, 1],
            [1, 1, 1, 1, -1, 1, -1],
            [4, 4, -4, -4, 0, 0, 0],
            [4, -4, -4, 4, 0, 0, 0],
            [4, -4, 4, -4, 0, 0, 0],
        ]
        all_s = [(j1, j2, j3, l1, l2, l3)
                 for j1 in range(u + 1)
                 for j2 in range(u - j1 + 1)
                 for j3 in range(u - j1 - j2 + 1)
                 for l1 in range(u - j1 - j2 - j3 + 1)
                 for l2 in range(u - j1 - j2 - j3 - l1 + 1)
                 for l3 in range(u - j1 - j2 - j3 - l1 - l2 + 1)]
        comm = [s for s in all_s if (s[4] + s[5]) % 2 == 0]
        noncomm = [s for s in all_s if (s[4] + s[5]) % 2 == 1]
        comm_info = [
            (s, "_".join(map(str, s)), sum(s), 1, (u - sum(s), s[2], s[1], s[3], s[4], s[5]))
            for s in comm
        ]
    elif q == 3:
        # Exact Z[omega] pairs (a, b) = a + b*w summing output cell v' in c_out against s_in in c_in
        M1_zw = [
            [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0)],
            [(1, 0), (1, 0), (1, 0), (-1, -1), (0, 1)],
            [(1, 0), (1, 0), (1, 0), (0, 1), (-1, -1)],
            [(3, 0), (0, 3), (-3, -3), (0, 0), (0, 0)],
            [(3, 0), (-3, -3), (0, 3), (0, 0), (0, 0)],
        ]
        all_s = [(j1, j2, l1, l2)
                 for j1 in range(u + 1)
                 for j2 in range(u - j1 + 1)
                 for l1 in range(u - j1 - j2 + 1)
                 for l2 in range(u - j1 - j2 - l1 + 1)]
        comm_states = [s for s in all_s if (s[2] - s[3]) % 3 == 0]
        noncomm = [s for s in all_s if (s[2] - s[3]) % 3 != 0]
        seen = set()
        orbs: List[Tuple[Tuple[int, ...], ...]] = []
        for s in comm_states:
            if s in seen:
                continue
            phi = (s[1], s[0], s[3], s[2])
            elems = tuple(sorted({s, phi}))
            seen.update(elems)
            orbs.append(elems)

        shifts = [1 << (6 * co) for co in range(5)]
        L_terms = [
            [(shifts[co], M1_zw[co][ci][0], M1_zw[co][ci][1])
             for co in range(5) if M1_zw[co][ci] != (0, 0)]
            for ci in range(5)
        ]

        def pack_tup3(j0: int, s: Tuple[int, ...]) -> int:
            return j0 + s[0] * shifts[1] + s[1] * shifts[2] + s[2] * shifts[3] + s[3] * shifts[4]

        def unpack_state3(ex: int) -> Tuple[int, int, int, int]:
            return ((ex >> 6) & 63, (ex >> 12) & 63, (ex >> 18) & 63, (ex >> 24) & 63)

        poly_dp3: Dict[int, Tuple[Dict[int, int], Dict[int, int]]] = {0: ({0: 1}, {})}
        for deg in range(u):
            nxt_dp3: Dict[int, Tuple[Dict[int, int], Dict[int, int]]] = {}

            def gen3(rem: int, pos: int, key: int, min_ci: int, min_len: int) -> None:
                if pos == 4:
                    if rem > 0 and len(L_terms[4]) < min_len:
                        min_ci = 4
                    k_int = key + rem * shifts[4]
                    if deg + 1 == u:
                        l1 = (k_int >> 18) & 63
                        l2 = (k_int >> 24) & 63
                        if (l1 - l2) % 3 != 0:
                            return
                        j1 = (k_int >> 6) & 63
                        j2 = (k_int >> 12) & 63
                        if (j2, j1, l2, l1) < (j1, j2, l1, l2):
                            return
                    pre, pim = poly_dp3[k_int - shifts[min_ci]]
                    ore: Dict[int, int] = {}
                    oim: Dict[int, int] = {}
                    for sh, la, lb in L_terms[min_ci]:
                        if la != 0 and lb == 0:
                            for me, ca in pre.items():
                                ne = me + sh
                                ore[ne] = ore.get(ne, 0) + ca * la
                            for me, cb in pim.items():
                                ne = me + sh
                                oim[ne] = oim.get(ne, 0) + cb * la
                        elif la == 0 and lb != 0:
                            for me, ca in pre.items():
                                ne = me + sh
                                oim[ne] = oim.get(ne, 0) + ca * lb
                            for me, cb in pim.items():
                                ne = me + sh
                                ore[ne] = ore.get(ne, 0) - cb * lb
                                oim[ne] = oim.get(ne, 0) - cb * lb
                        else:
                            for me, ca in pre.items():
                                ne = me + sh
                                ore[ne] = ore.get(ne, 0) + ca * la
                                oim[ne] = oim.get(ne, 0) + ca * lb
                            for me, cb in pim.items():
                                ne = me + sh
                                ore[ne] = ore.get(ne, 0) - cb * lb
                                oim[ne] = oim.get(ne, 0) + cb * (la - lb)
                    nxt_dp3[k_int] = (ore, oim)
                    return
                sh_p = shifts[pos]
                tlen = len(L_terms[pos])
                for v in range(rem + 1):
                    mc, ml = (pos, tlen) if (v > 0 and tlen < min_len) else (min_ci, min_len)
                    gen3(rem - v, pos + 1, key + v * sh_p, mc, ml)

            gen3(deg + 1, 0, 0, -1, 999)
            poly_dp3 = nxt_dp3

        comm_idx_map = {orbs[o][0]: o for o in range(len(orbs))}
        nc_idx_map = {s: idx for idx, s in enumerate(noncomm)}
        M_comm = [[0] * len(orbs) for _ in range(len(orbs))]
        M_noncomm = [[0] * len(orbs) for _ in range(len(noncomm))]
        for o_col, elems in enumerate(orbs):
            rep = elems[0]
            ore, oim = poly_dp3[pack_tup3(u - sum(rep), rep)]
            all_ex = set(ore.keys()) | set(oim.keys())
            if len(elems) == 1:
                for ex in all_ex:
                    if oim.get(ex, 0) != 0:
                        raise RuntimeError(f"q=3 imaginary remainder nonzero at {ex}")
                    rv = ore.get(ex, 0)
                    if rv == 0:
                        continue
                    st = unpack_state3(ex)
                    if st in comm_idx_map:
                        M_comm[comm_idx_map[st]][o_col] = rv
                    elif st in nc_idx_map:
                        M_noncomm[nc_idx_map[st]][o_col] = rv
            else:
                # L_2(y) = conj(L_1(y)) and L_4(y) = conj(L_3(y)) at SAME y, so
                # P(phi(s))[ex] == conj(P(s)[ex]) => (a+bw) + conj(a+bw) = (2a - b) + 0*w identically!
                for ex in all_ex:
                    rv = 2 * ore.get(ex, 0) - oim.get(ex, 0)
                    if rv == 0:
                        continue
                    st = unpack_state3(ex)
                    if st in comm_idx_map:
                        M_comm[comm_idx_map[st]][o_col] = rv
                    elif st in nc_idx_map:
                        M_noncomm[nc_idx_map[st]][o_col] = rv
        comm_info = [
            (elems[0], "_".join(map(str, elems[0])), sum(elems[0]), len(elems), None)
            for elems in orbs
        ]
        return comm_info, noncomm, M_comm, M_noncomm
    else:
        raise ValueError(f"Unsupported q={q} for hxrx_split_lp (only 2,3,4)")

    # Bit-packed incremental Z-polynomial DP for q in (2, 4)
    C_dim = len(M1)
    shifts_z = [1 << (6 * co) for co in range(C_dim)]
    L_terms_z = [
        [(shifts_z[co], M1[co][ci]) for co in range(C_dim) if M1[co][ci] != 0]
        for ci in range(C_dim)
    ]

    def pack_tup_z(s: Tuple[int, ...]) -> int:
        res = u - sum(s)
        for idx, val in enumerate(s, start=1):
            res += val * shifts_z[idx]
        return res

    def unpack_state_z(ex: int) -> Tuple[int, ...]:
        return tuple((ex >> (6 * c)) & 63 for c in range(1, C_dim))

    poly_dp_z: Dict[int, Dict[int, int]] = {0: {0: 1}}
    for deg in range(u):
        nxt_dp_z: Dict[int, Dict[int, int]] = {}

        def gen_z(rem: int, pos: int, key: int, min_ci: int, min_len: int) -> None:
            if pos == C_dim - 1:
                if rem > 0 and len(L_terms_z[pos]) < min_len:
                    min_ci = pos
                k_int = key + rem * shifts_z[pos]
                if deg + 1 == u:
                    c_a = (k_int >> (6 * (C_dim - 2))) & 63
                    c_b = (k_int >> (6 * (C_dim - 1))) & 63
                    if (c_a + c_b) & 1:
                        return
                pp = poly_dp_z[k_int - shifts_z[min_ci]]
                out_poly: Dict[int, int] = {}
                for m_exp, coeff in pp.items():
                    for sh, l_val in L_terms_z[min_ci]:
                        ne = m_exp + sh
                        nv = out_poly.get(ne, 0) + coeff * l_val
                        if nv == 0:
                            out_poly.pop(ne, None)
                        else:
                            out_poly[ne] = nv
                nxt_dp_z[k_int] = out_poly
                return
            sh_p = shifts_z[pos]
            tlen = len(L_terms_z[pos])
            for v in range(rem + 1):
                mc, ml = (pos, tlen) if (v > 0 and tlen < min_len) else (min_ci, min_len)
                gen_z(rem - v, pos + 1, key + v * sh_p, mc, ml)

        gen_z(deg + 1, 0, 0, -1, 999)
        poly_dp_z = nxt_dp_z

    comm_idx_map_z = {s: idx for idx, s in enumerate(comm)}
    nc_idx_map_z = {s: idx for idx, s in enumerate(noncomm)}
    n_c = len(comm)
    M_comm_z = [[0] * n_c for _ in range(n_c)]
    M_noncomm_z = [[0] * n_c for _ in range(len(noncomm))]
    for col_idx, s in enumerate(comm):
        for ex, val in poly_dp_z[pack_tup_z(s)].items():
            st = unpack_state_z(ex)
            if st in comm_idx_map_z:
                M_comm_z[comm_idx_map_z[st]][col_idx] = val
            else:
                M_noncomm_z[nc_idx_map_z[st]][col_idx] = val
    return comm_info, noncomm, M_comm_z, M_noncomm_z


def build_hxrx_split_lp_resolver(prob: Dict[str, Any]) -> Tuple[Any, Dict[str, Any]]:
    """Build exact Fraction sparse constraint resolver for canonical 'hxrx_split_lp'."""
    q = int(prob["q"])
    n = int(prob["n"])
    k = int(prob["k"])
    d = int(prob["d"])
    u = int(prob["u"])
    if not (1 <= u <= n):
        raise ValueError(f"Invalid u={u} for n={n}")
    t = n - u
    fixed_A = prob.get("fixed_A")
    code_type = prob.get("code_type", "general")
    global_case = prob.get("global_case")
    force_ge1_w = prob.get("force_a_ge1_weight")

    ok_z, z_info = _infer_verified_zero_A(prob, allow_sub_cuts=(force_ge1_w is None))
    if not ok_z:
        raise ValueError(z_info)
    zero_vars, is_pure = z_info

    if fixed_A is not None and (len(fixed_A) != n + 1 or int(fixed_A[0]) != 1):
        raise ValueError("Invalid fixed_A")
    nz_err = _validate_nonzero_A_assumptions(zero_vars, fixed_A, u=u, force_ge1_w=force_ge1_w)
    if nz_err is not None:
        raise ValueError(nz_err)
    active_A = [w for w in range(1, n + 1) if w not in zero_vars] if fixed_A is None else []

    comm_info, noncomm, M_comm, M_noncomm = _hxrx_states_and_matrix(q, u)
    n_c = len(comm_info)
    n_x = (t + 1) * n_c
    a_col = {w: n_x + 1 + idx for idx, w in enumerate(active_A)}

    key_to_cidx = {item[1]: idx for idx, item in enumerate(comm_info)}
    state_to_cidx = {item[0]: idx for idx, item in enumerate(comm_info)}
    nc_key_to_idx = {"_".join(map(str, s)): idx for idx, s in enumerate(noncomm)}

    Q = q * q
    q_nk = q ** (n - k)
    Knorm = Fraction(1, q_nk)
    MH = [[krawtchouk(Q, t, ip, i) for i in range(t + 1)] for ip in range(t + 1)]

    def pack_global_A_row(full_coeffs: List[Fraction]) -> Dict[int, Fraction]:
        out: Dict[int, Fraction] = {}
        if fixed_A is not None:
            val = sum(full_coeffs[w] * Fraction(int(fixed_A[w])) for w in range(n + 1))
            if val != 0:
                out[0] = val
            return out
        if full_coeffs[0] != 0:
            out[0] = full_coeffs[0]
        for w, col in a_col.items():
            if full_coeffs[w] != 0:
                out[col] = full_coeffs[w]
        return out

    def x_col(i: int, c_idx: int) -> int:
        return 1 + i * n_c + c_idx

    zero_key = "_".join(["0"] * len(comm_info[0][0]))
    ref_tup = (u,) + (0,) * (len(comm_info[0][0]) - 1)
    ref_key = "_".join(map(str, ref_tup))
    if q == 3:
        # canonical rep of orb(g) has j1=0, j2=u because sorted({(u,0,0,0), (0,u,0,0)})[0] == (0,u,0,0)
        ref_key = "_".join(map(str, (0, u, 0, 0)))

    # Precompute indices grouped by total weight w for marg_w_{w}
    x_by_wt: Dict[int, List[Tuple[int, int]]] = {w: [] for w in range(n + 1)}
    for i in range(t + 1):
        for c_idx, (_, _, wu, mult, _) in enumerate(comm_info):
            x_by_wt[i + wu].append((x_col(i, c_idx), mult))

    def resolve_row(rid: str) -> Optional[Tuple[str, Dict[int, Fraction]]]:
        if rid == "id_0":
            return ("eq", {0: Fraction(-1), x_col(0, key_to_cidx[zero_key]): Fraction(1)})
        if rid == "ref_g":
            if ref_key not in key_to_cidx:
                return None
            return ("eq", {0: Fraction(-1), x_col(0, key_to_cidx[ref_key]): Fraction(1)})
        if rid == "norm":
            d_row: Dict[int, Fraction] = {0: Fraction(-q_nk)}
            for i in range(t + 1):
                for c_idx, (_, _, _, mult, _) in enumerate(comm_info):
                    d_row[x_col(i, c_idx)] = Fraction(mult)
            return ("eq", d_row)
        if rid == "g_norm" and fixed_A is None:
            return ("eq", pack_global_A_row([Fraction(1 - q_nk)] + [Fraction(1)] * n))
        if rid.startswith("g_mw_") and fixed_A is None:
            j = int(rid[5:])
            if not (1 <= j <= n):
                return None
            row = [Knorm * krawtchouk(Q, n, j, i) for i in range(n + 1)]
            row[j] -= 1
            return ("eq" if j < d else "ge", pack_global_A_row(row))
        if rid.startswith("g_shadow_") and fixed_A is None:
            j = int(rid[9:])
            if not (0 <= j <= n):
                return None
            row = [Knorm * Fraction((-1) ** i, (q - 1) ** i) * krawtchouk(Q, n, j, i) for i in range(n + 1)]
            return ("ge", pack_global_A_row(row))
        if q == 2 and rid in ("g_type1_even_sum", "g_case_even_A", "g_case_odd_A", "g_case_even_B"):
            gc = 1 if (rid == "g_type1_even_sum" or code_type in ("type1", "type1_pure")) else global_case
            if gc not in (1, 2, 3):
                return None
            sigma0, tau0 = _q2_binary_case_constants(n, k, gc)
            if rid in ("g_type1_even_sum", "g_case_even_A"):
                r = [Fraction(-sigma0)] + [Fraction(1 if i % 2 == 0 else 0) for i in range(1, n + 1)]
                r[0] += 1
                return ("eq", pack_global_A_row(r))
            if rid == "g_case_odd_A" and gc in (2, 3):
                r = [Fraction(0)] + [Fraction(1 if i % 2 == 1 else 0) for i in range(1, n + 1)]
                return ("eq", pack_global_A_row(r))
            if rid == "g_case_even_B":
                r = [Fraction(-tau0)] + [Fraction(0)] * n
                for j in range(0, n + 1, 2):
                    for i in range(n + 1):
                        r[i] += Knorm * krawtchouk(Q, n, j, i)
                return ("eq", pack_global_A_row(r))
            return None
        if force_ge1_w is not None and rid == f"a_ge1_{force_ge1_w}":
            fw = int(force_ge1_w)
            r = [Fraction(0)] * (n + 1)
            r[0] = Fraction(-1) if fw > 0 else Fraction(0)
            if fw > 0:
                r[fw] = Fraction(1)
            return ("ge", pack_global_A_row(r))
        if rid.startswith("orbit_") and q in (2, 4):
            parts = rid.split("_", 2)
            i = int(parts[1])
            s_key = parts[2]
            if not (0 <= i <= t) or s_key not in key_to_cidx:
                return None
            c1 = key_to_cidx[s_key]
            st, _, _, _, phi = comm_info[c1]
            if phi is None or not (st < phi):
                return None
            c2 = state_to_cidx[phi]
            return ("eq", {x_col(i, c1): Fraction(1), x_col(i, c2): Fraction(-1)})
        if rid.startswith("marg_w_"):
            w = int(rid[7:])
            if not (0 <= w <= n):
                return None
            d_row = {col: Fraction(mult) for col, mult in x_by_wt[w]}
            if w == 0:
                d_row[0] = Fraction(-1)
            elif fixed_A is not None:
                val = -Fraction(int(fixed_A[w]))
                if val != 0:
                    d_row[0] = val
            elif w not in zero_vars:
                d_row[a_col[w]] = Fraction(-1)
            return ("eq", d_row)
        if rid.startswith("comm_"):
            parts = rid.split("_", 2)
            ip = int(parts[1])
            s_key = parts[2]
            if not (0 <= ip <= t) or s_key not in nc_key_to_idx:
                return None
            r_idx = nc_key_to_idx[s_key]
            row_nc = M_noncomm[r_idx]
            d_row = {}
            for i in range(t + 1):
                mh = MH[ip][i]
                if mh == 0:
                    continue
                for c_idx in range(n_c):
                    mv = row_nc[c_idx]
                    if mv != 0:
                        d_row[x_col(i, c_idx)] = Knorm * mh * mv
            return ("eq", d_row)
        if rid.startswith("kl_eq_") or rid.startswith("kl_ge_"):
            is_eq = rid.startswith("kl_eq_")
            parts = rid.split("_", 3)
            ip = int(parts[2])
            idx_key = parts[3]
            if not (0 <= ip <= t) or idx_key not in key_to_cidx:
                return None
            c_idx = key_to_cidx[idx_key]
            wu = comm_info[c_idx][2]
            if is_eq and not (ip + wu < d):
                return None
            if (not is_eq) and not (ip + wu >= d):
                return None
            row_c = M_comm[c_idx]
            d_row = {}
            for i in range(t + 1):
                mh = MH[ip][i]
                if mh == 0:
                    continue
                for col_c in range(n_c):
                    mv = row_c[col_c]
                    if mv != 0:
                        d_row[x_col(i, col_c)] = Knorm * mh * mv
            xc = x_col(ip, c_idx)
            nv = d_row.get(xc, Fraction(0)) - 1
            if nv == 0:
                d_row.pop(xc, None)
            else:
                d_row[xc] = nv
            return ("eq" if is_eq else "ge", d_row)
        if rid.startswith("pure_zero_") or rid.startswith("odd_zero_") or rid.startswith("zero_w_"):
            parts = rid.split("_", 3)
            i = int(parts[2])
            idx_key = parts[3]
            if not (0 <= i <= t) or idx_key not in key_to_cidx:
                return None
            c_idx = key_to_cidx[idx_key]
            w = i + comm_info[c_idx][2]
            if rid.startswith("pure_zero_"):
                if not (is_pure and 1 <= w < d):
                    return None
            elif rid.startswith("odd_zero_"):
                if not (q == 2 and (w % 2 == 1) and (
                    (fixed_A is not None and all(int(fixed_A[ww]) == 0 for ww in range(1, n + 1, 2)))
                    or (fixed_A is None and all(ww in zero_vars for ww in range(1, n + 1, 2)))
                )):
                    return None
            else:
                if not ((fixed_A is not None and int(fixed_A[w]) == 0) or (w in zero_vars)):
                    return None
            return ("eq", {x_col(i, c_idx): Fraction(1)})
        return None

    return resolve_row, {"n_vars": n_x + len(active_A), "n_comm": n_c}


def _rxry_twist_matrices(t: int, u: int) -> Tuple[List[Tuple[int, int, int]], List[Tuple[int, int, int]], Dict[str, List[List[int]]], Dict[str, List[List[int]]]]:
    """Build exact integer polynomial matrices M_T(tau_T) and M_U(tau_U) using column twists."""
    M_MW = [
        [1, 1, 1, 1],
        [1, 1, -1, -1],
        [1, -1, 1, -1],
        [1, -1, -1, 1],
    ]
    cells_T = [[0], [1], [2, 3]]
    cells_U = [[0], [2], [1, 3]]

    def build_Q(tau_str: str, cells: List[List[int]]) -> List[List[int]]:
        tau = [0, int(tau_str[0]), int(tau_str[1]), int(tau_str[2])]
        Q = [[0] * 3 for _ in range(3)]
        for a_out in range(3):
            for b_in in range(3):
                vals = set()
                for q_rep in cells[b_in]:
                    s = sum(M_MW[p][q_rep] * (-1 if tau[q_rep] else 1) for p in cells[a_out])
                    vals.add(s)
                if len(vals) != 1:
                    raise RuntimeError(f"Twist {tau_str} does not descend to cell {b_in}")
                Q[a_out][b_in] = next(iter(vals))
        return Q

    def poly_matrix_3(Q: List[List[int]], size: int) -> Tuple[List[Tuple[int, int, int]], List[List[int]]]:
        buckets = [(c0, c1, size - c0 - c1)
                   for c0 in range(size + 1)
                   for c1 in range(size - c0 + 1)]
        b_idx = {b: idx for idx, b in enumerate(buckets)}
        L_terms = [
            [(tuple(1 if k == co else 0 for k in range(3)), Q[co][ci])
             for co in range(3) if Q[co][ci] != 0]
            for ci in range(3)
        ]
        poly_dp: Dict[Tuple[int, int, int], Dict[Tuple[int, int, int], int]] = {(0, 0, 0): {(0, 0, 0): 1}}
        for deg in range(size):
            nxt: Dict[Tuple[int, int, int], Dict[Tuple[int, int, int], int]] = {}
            for c0 in range(deg + 2):
                for c1 in range(deg + 1 - c0 + 1):
                    c2 = deg + 1 - c0 - c1
                    tup = (c0, c1, c2)
                    ci = 0 if c0 > 0 else (1 if c1 > 0 else 2)
                    p_tup = (c0 - (ci == 0), c1 - (ci == 1), c2 - (ci == 2))
                    out_p: Dict[Tuple[int, int, int], int] = {}
                    for m_exp, coeff in poly_dp[p_tup].items():
                        for step_exp, qval in L_terms[ci]:
                            ne = (m_exp[0] + step_exp[0], m_exp[1] + step_exp[1], m_exp[2] + step_exp[2])
                            nv = out_p.get(ne, 0) + coeff * qval
                            if nv == 0:
                                out_p.pop(ne, None)
                            else:
                                out_p[ne] = nv
                    nxt[tup] = out_p
            poly_dp = nxt
        mat = [[0] * len(buckets) for _ in range(len(buckets))]
        for col, b in enumerate(buckets):
            for ex, val in poly_dp[b].items():
                mat[b_idx[ex]][col] = val
        return buckets, mat

    T_buckets: List[Tuple[int, int, int]] = []
    U_buckets: List[Tuple[int, int, int]] = []
    MT: Dict[str, List[List[int]]] = {}
    MU: Dict[str, List[List[int]]] = {}
    for tauT in ("000", "011", "100", "111"):
        T_buckets, MT[tauT] = poly_matrix_3(build_Q(tauT, cells_T), t)
    for tauU in ("000", "101", "010", "111"):
        U_buckets, MU[tauU] = poly_matrix_3(build_Q(tauU, cells_U), u)
    return T_buckets, U_buckets, MT, MU


def _rxry_required_branches(n: int, k: int, u: int, fixed_A: Optional[List[int]], code_type: str, explicit_gc: Optional[int]) -> Tuple[Dict[int, Tuple[int, int]], set[Tuple[int, int, str]]]:
    """Return allowed global_cases dict and exact required (global_case, qy_case, yu_mode) set."""
    if fixed_A is not None:
        if any(int(fixed_A[w]) > 0 for w in range(1, n + 1, 2)):
            gc = 1
        else:
            q_nk = 1 << (n - k)
            b_even_raw = sum(sum(krawtchouk(4, n, j, i) for j in range(0, n + 1, 2)) * int(fixed_A[i]) for i in range(n + 1))
            _, t2 = _q2_binary_case_constants(n, k, 2)
            _, t3 = _q2_binary_case_constants(n, k, 3)
            if b_even_raw == q_nk * t2 and n % 2 == 0:
                gc = 2
            elif b_even_raw == q_nk * t3 and n % 2 == 1:
                gc = 3
            else:
                raise ValueError("fixed_A fails binary three-type Case 1/2/3 parity invariant")
        gcs = [gc]
    elif explicit_gc in (1, 2, 3):
        gcs = [int(explicit_gc)]
    elif code_type in ("type1", "type1_pure"):
        gcs = [1]
    elif code_type in ("type2", "type2_pure"):
        if n % 2 != 0:
            raise ValueError("Type II requires n even")
        gcs = [2]
    elif code_type in ("type3", "type3_pure"):
        if n % 2 != 1:
            raise ValueError("Type III requires n odd")
        gcs = [3]
    else:
        gcs = [1, 2, 3]

    gc_consts = {gc: _q2_binary_case_constants(n, k, gc) for gc in gcs}
    required: set[Tuple[int, int, str]] = set()
    for gc in gcs:
        for qc in (1, 2, 3):
            if gc in (2, 3) and qc in (2, 3) and (u % 2 == 1 or gc != qc):
                continue
            for ym in ("outside_normalizer", "normalizer_logical", "normalizer_stabilizer"):
                if u % 2 == 1 and ym != "outside_normalizer":
                    continue
                if gc in (2, 3) and qc in (2, 3) and ym == "outside_normalizer":
                    continue
                if ((gc == 1) ^ (qc == 1)) and ym != "outside_normalizer":
                    continue
                required.add((gc, qc, ym))
    return gc_consts, required


def verify_rxry_split_lp_cert(cert: Dict[str, Any]) -> Tuple[bool, str]:
    """Independently verify 'rxry_split_lp' (direct Farkas OR complete outer_branches + MILP branch_tree)."""
    prob = cert["problem"]
    if int(prob["q"]) != 2:
        return False, "rxry_split_lp only applies to q=2"
    n = int(prob["n"])
    k = int(prob["k"])
    d = int(prob["d"])
    u = int(prob["u"])
    if not (1 <= u <= n):
        return False, f"Invalid u={u} for n={n}"
    t = n - u
    fixed_A = prob.get("fixed_A")
    code_type = prob.get("code_type", "general")
    explicit_gc = prob.get("global_case")
    force_ge1_w = prob.get("force_a_ge1_weight")

    ok_z, z_info = _infer_verified_zero_A(prob, allow_sub_cuts=(force_ge1_w is None))
    if not ok_z:
        return False, str(z_info)
    zero_vars, is_pure = z_info
    if fixed_A is not None and (len(fixed_A) != n + 1 or int(fixed_A[0]) != 1):
        return False, "Invalid fixed_A"
    nz_err = _validate_nonzero_A_assumptions(zero_vars, fixed_A, u=u, force_ge1_w=force_ge1_w)
    if nz_err is not None:
        return False, nz_err

    gc_consts, required_branches = _rxry_required_branches(n, k, u, fixed_A, code_type, explicit_gc)
    T_buckets, U_buckets, MT, MU = _rxry_twist_matrices(t, u)
    nT, nU = len(T_buckets), len(U_buckets)
    n_b = nT * nU
    active_A = [w for w in range(1, n + 1) if w not in zero_vars] if fixed_A is None else []
    a_col = {w: n_b + 1 + idx for idx, w in enumerate(active_A)}

    b_keys: List[str] = []
    b_wt: List[int] = []
    b_qpair: List[int] = []
    b_py: List[int] = []
    b_phi_y: List[int] = []
    b_cap: List[int] = []
    key_to_bidx: Dict[str, int] = {}
    t_idx_map = {bT: ti for ti, bT in enumerate(T_buckets)}
    u_idx_map = {bU: ui for ui, bU in enumerate(U_buckets)}
    t_fac = math.factorial(t)
    u_fac = math.factorial(u)
    t_mult = [
        (t_fac // (math.factorial(bT[0]) * math.factorial(bT[1]) * math.factorial(bT[2]))) * (1 << bT[2])
        for bT in T_buckets
    ]
    u_mult = [
        (u_fac // (math.factorial(bU[0]) * math.factorial(bU[1]) * math.factorial(bU[2]))) * (1 << bU[2])
        for bU in U_buckets
    ]

    for ti, bT in enumerate(T_buckets):
        for ui, bU in enumerate(U_buckets):
            idx = ti * nU + ui
            key = f"{bT[0]}_{bT[1]}_{bT[2]}__{bU[0]}_{bU[1]}_{bU[2]}"
            b_keys.append(key)
            key_to_bidx[key] = idx
            b_wt.append(bT[1] + bT[2] + bU[1] + bU[2])
            b_qpair.append((bT[1] + bT[2] + bU[1]) & 1)
            b_py.append(bU[2] & 1)
            b_cap.append(t_mult[ti] * u_mult[ui])
            phi_ui = u_idx_map[(bU[1], bU[0], bU[2])]
            b_phi_y.append(ti * nU + phi_ui)

    SAME_PARITY_TWISTS = {
        ("000", "000"), ("111", "111"),
        ("000", "101"), ("011", "000"), ("011", "101"),
        ("100", "010"), ("100", "111"), ("111", "010"),
    }
    q_nk = 1 << (n - k)
    id_key = f"{t}_0_0__{u}_0_0"
    xu_key = f"{t}_0_0__0_0_{u}"
    yb_key = f"{t}_0_0__0_{u}_0"
    id_bidx = key_to_bidx[id_key]
    xu_bidx = key_to_bidx[xu_key]
    yb_bidx = key_to_bidx[yb_key]

    buckets_by_wt: Dict[int, List[int]] = {w: [] for w in range(n + 1)}
    for idx, wt in enumerate(b_wt):
        buckets_by_wt[wt].append(idx)
    s_T_indices = [ti * nU + u_idx_map[(u, 0, 0)] for ti in range(nT)]
    s_U_indices = [t_idx_map[(t, 0, 0)] * nU + ui for ui in range(nU)]

    def raw_tw_row(tauT: str, tauU: str, out_bidx: int) -> Dict[int, Fraction]:
        ti_o, ui_o = divmod(out_bidx, nU)
        mt_row = MT[tauT][ti_o]
        mu_row = MU[tauU][ui_o]
        out: Dict[int, Fraction] = {}
        for ti_i in range(nT):
            vt = mt_row[ti_i]
            if vt == 0:
                continue
            base = ti_i * nU
            for ui_i in range(nU):
                vu = mu_row[ui_i]
                if vu != 0:
                    out[1 + base + ui_i] = Fraction(vt * vu)
        return out

    def pack_global_A_row(full_coeffs: List[Fraction]) -> Dict[int, Fraction]:
        out: Dict[int, Fraction] = {}
        if fixed_A is not None:
            val = sum(full_coeffs[w] * Fraction(int(fixed_A[w])) for w in range(n + 1))
            if val != 0:
                out[0] = val
            return out
        if full_coeffs[0] != 0:
            out[0] = full_coeffs[0]
        for w, col in a_col.items():
            if full_coeffs[w] != 0:
                out[col] = full_coeffs[w]
        return out

    def verify_branch_leaf(gc: int, qc: int, ym: str, dual_u: List[Dict[str, Any]], cuts: List[Tuple[str, str, int]], label: str) -> Tuple[bool, str]:
        sigma0, tau0 = gc_consts[gc]
        TB = _q2_binary_case_constants(n, k, qc)[1]
        cut_rows: Dict[str, Tuple[str, Dict[int, Fraction]]] = {}
        for idx_c, (var_id, op, rhs_int) in enumerate(cuts):
            if var_id in key_to_bidx:
                vcol = 1 + key_to_bidx[var_id]
            elif var_id.startswith("A_") and fixed_A is None and int(var_id[2:]) in a_col:
                vcol = a_col[int(var_id[2:])]
            else:
                return False, f"Invalid cut var_id '{var_id}' in {label}"
            if op == "<=":
                crow = {0: Fraction(rhs_int), vcol: Fraction(-1)}  # rhs - x >= 0
            elif op == ">=":
                crow = {0: Fraction(-rhs_int), vcol: Fraction(1)}  # x - rhs >= 0
            else:
                return False, f"Invalid cut op '{op}' in {label}"
            cut_rows[f"cut_{idx_c}"] = ("ge", crow)
            cut_rows[f"cut_{var_id}_{op}_{rhs_int}"] = ("ge", crow)

        def resolve_row(rid: str) -> Optional[Tuple[str, Dict[int, Fraction]]]:
            if rid in cut_rows:
                return cut_rows[rid]
            if rid == "rxry_id0":
                return ("eq", {0: Fraction(-1), 1 + id_bidx: Fraction(1)})
            if rid == "rxry_ref_xu":
                return ("ge", {0: Fraction(-1), 1 + xu_bidx: Fraction(1)})
            if rid == "rxry_norm":
                d_row = {0: Fraction(-q_nk)}
                for idx in range(n_b):
                    d_row[1 + idx] = Fraction(1)
                return ("eq", d_row)
            if rid == "g_norm" and fixed_A is None:
                return ("eq", pack_global_A_row([Fraction(1 - q_nk)] + [Fraction(1)] * n))
            if rid.startswith("g_mw_") and fixed_A is None:
                j = int(rid[5:])
                if not (1 <= j <= n):
                    return None
                r = [Fraction(krawtchouk(4, n, j, i), q_nk) for i in range(n + 1)]
                r[j] -= 1
                return ("eq" if j < d else "ge", pack_global_A_row(r))
            if rid.startswith("g_shadow_") and fixed_A is None:
                j = int(rid[9:])
                if not (0 <= j <= n):
                    return None
                r = [Fraction(((-1) ** i) * krawtchouk(4, n, j, i), q_nk) for i in range(n + 1)]
                return ("ge", pack_global_A_row(r))
            if rid.startswith("rxry_marg_w_"):
                w = int(rid[12:])
                if not (0 <= w <= n):
                    return None
                d_row = {1 + idx: Fraction(1) for idx in buckets_by_wt[w]}
                if w == 0:
                    d_row[0] = Fraction(-1)
                elif fixed_A is not None:
                    val = -Fraction(int(fixed_A[w]))
                    if val != 0:
                        d_row[0] = val
                elif w not in zero_vars:
                    d_row[a_col[w]] = Fraction(-1)
                return ("eq", d_row)
            if rid == "rxry_global_case_even_A":
                d_row = {0: Fraction(-sigma0)}
                for idx in range(n_b):
                    if b_wt[idx] % 2 == 0:
                        d_row[1 + idx] = Fraction(1)
                return ("eq", d_row)
            if rid == "rxry_global_case_odd_A" and gc in (2, 3):
                return ("eq", {1 + idx: Fraction(1) for idx in range(n_b) if b_wt[idx] % 2 == 1})
            if rid == "rxry_global_case_even_B":
                d_row: Dict[int, Fraction] = {0: Fraction(-q_nk * tau0)}
                for idx in range(n_b):
                    if b_wt[idx] % 2 == 0:
                        for col, val in raw_tw_row("000", "000", idx).items():
                            nv = d_row.get(col, Fraction(0)) + val
                            if nv == 0:
                                d_row.pop(col, None)
                            else:
                                d_row[col] = nv
                return ("eq", d_row)
            if rid == "rxry_qy_case_A":
                if qc == 1:
                    d_row = {0: Fraction(-(1 << (n - k - 1)))}
                    for idx in range(n_b):
                        if b_qpair[idx] == 0:
                            d_row[1 + idx] = Fraction(1)
                    return ("eq", d_row)
                return ("eq", {1 + idx: Fraction(1) for idx in range(n_b) if b_qpair[idx] == 1})
            if rid == "rxry_qy_case_B":
                d_row = {0: Fraction(-q_nk * TB)}
                for idx in range(n_b):
                    if b_qpair[idx] == 0:
                        for col, val in raw_tw_row("000", "000", idx).items():
                            nv = d_row.get(col, Fraction(0)) + val
                            if nv == 0:
                                d_row.pop(col, None)
                            else:
                                d_row[col] = nv
                return ("eq", d_row)
            if rid.startswith("rxry_kl_eq_") or rid.startswith("rxry_kl_ge_"):
                is_eq = rid.startswith("rxry_kl_eq_")
                b_key = rid[11:]
                if b_key not in key_to_bidx:
                    return None
                idx = key_to_bidx[b_key]
                if (is_eq and b_wt[idx] >= d) or ((not is_eq) and b_wt[idx] < d):
                    return None
                d_row = raw_tw_row("000", "000", idx)
                nv = d_row.get(1 + idx, Fraction(0)) - q_nk
                if nv == 0:
                    d_row.pop(1 + idx, None)
                else:
                    d_row[1 + idx] = nv
                return ("eq" if is_eq else "ge", d_row)
            if rid.startswith("rxry_pure_zero_"):
                b_key = rid[15:]
                if not is_pure or b_key not in key_to_bidx:
                    return None
                idx = key_to_bidx[b_key]
                if not (1 <= b_wt[idx] < d):
                    return None
                return ("eq", {1 + idx: Fraction(1)})
            if rid.startswith("rxry_twist_"):
                rest = rid[11:]
                parts = rest.split("__", 2)
                if len(parts) != 3:
                    return None
                tauT, tauU = parts[0], parts[1]
                b_key = parts[2]
                if (tauT, tauU) not in SAME_PARITY_TWISTS or b_key not in key_to_bidx:
                    return None
                return ("ge", raw_tw_row(tauT, tauU, key_to_bidx[b_key]))
            if rid.startswith("rxry_cap_B_") or rid.startswith("rxry_cap_S_"):
                is_B = rid.startswith("rxry_cap_B_")
                b_key = rid[11:]
                if b_key not in key_to_bidx:
                    return None
                idx = key_to_bidx[b_key]
                raw = raw_tw_row("000" if is_B else "111", "000" if is_B else "111", idx)
                d_row = {0: Fraction(q_nk * b_cap[idx])}
                for col, val in raw.items():
                    d_row[col] = -val
                return ("ge", d_row)
            if rid == "rxry_yu_A_eq0":
                if ym not in ("outside_normalizer", "normalizer_logical"):
                    return None
                return ("eq", {1 + yb_bidx: Fraction(1)})
            if rid == "rxry_yu_A_eq1":
                if ym != "normalizer_stabilizer":
                    return None
                return ("eq", {0: Fraction(-1), 1 + yb_bidx: Fraction(1)})
            if rid == "rxry_yu_B_eq0":
                if ym != "outside_normalizer":
                    return None
                return ("eq", raw_tw_row("000", "000", yb_bidx))
            if rid == "rxry_yu_B_eq1":
                if ym not in ("normalizer_logical", "normalizer_stabilizer"):
                    return None
                d_row = raw_tw_row("000", "000", yb_bidx)
                d_row[0] = Fraction(-q_nk)
                return ("eq", d_row)
            if rid.startswith("rxry_yu_comm_"):
                kind_c = rid[13:14]
                b_key = rid[15:]
                if b_key not in key_to_bidx or rid[14:15] != "_":
                    return None
                idx = key_to_bidx[b_key]
                if kind_c == "A" and ym in ("normalizer_logical", "normalizer_stabilizer") and b_py[idx] == 1:
                    return ("eq", {1 + idx: Fraction(1)})
                if kind_c == "B" and ym == "normalizer_stabilizer" and b_py[idx] == 1:
                    return ("eq", raw_tw_row("000", "000", idx))
                if kind_c == "S" and ym == "normalizer_stabilizer" and b_py[idx] == (1 - (u & 1)):
                    return ("eq", raw_tw_row("111", "111", idx))
                return None
            if rid.startswith("rxry_yu_orb_"):
                kind_o = rid[12:13]
                b_key = rid[14:]
                if b_key not in key_to_bidx or rid[13:14] != "_":
                    return None
                idx = key_to_bidx[b_key]
                phi_idx = b_phi_y[idx]
                if not (idx < phi_idx):
                    return None
                if kind_o == "A" and ym == "normalizer_stabilizer":
                    return ("eq", {1 + idx: Fraction(1), 1 + phi_idx: Fraction(-1)})
                if kind_o in ("B", "S") and ym in ("normalizer_logical", "normalizer_stabilizer"):
                    tt = "000" if kind_o == "B" else "111"
                    r1 = raw_tw_row(tt, tt, idx)
                    r2 = raw_tw_row(tt, tt, phi_idx)
                    d_row = dict(r1)
                    for col, val in r2.items():
                        nv = d_row.get(col, Fraction(0)) - val
                        if nv == 0:
                            d_row.pop(col, None)
                        else:
                            d_row[col] = nv
                    return ("eq", d_row)
                return None
            if rid.startswith("rxry_clean_dim_") or rid.startswith("rxry_clean_norm_"):
                is_dim = rid.startswith("rxry_clean_dim_")
                blk = rid[15:] if is_dim else rid[16:]
                if blk not in ("T", "U"):
                    return None
                c_sz = t if blk == "T" else u
                if not (c_sz < d):
                    return None
                c_idxs = s_T_indices if blk == "T" else s_U_indices
                o_idxs = s_U_indices if blk == "T" else s_T_indices
                if is_dim:
                    exp_pow = n - k - 2 * c_sz
                    if exp_pow >= 0:
                        m_O, m_C = Fraction(1), Fraction(-(1 << exp_pow))
                    else:
                        m_O, m_C = Fraction(1 << (-exp_pow)), Fraction(-1)
                    d_row: Dict[int, Fraction] = {}
                    for idx in o_idxs:
                        d_row[1 + idx] = d_row.get(1 + idx, Fraction(0)) + m_O
                    for idx in c_idxs:
                        d_row[1 + idx] = d_row.get(1 + idx, Fraction(0)) + m_C
                    d_row = {col: val for col, val in d_row.items() if val != 0}
                    return ("eq", d_row)
                else:
                    d_row = {}
                    for idx in o_idxs:
                        for col, val in raw_tw_row("000", "000", idx).items():
                            d_row[col] = d_row.get(col, Fraction(0)) + val
                        d_row[1 + idx] = d_row.get(1 + idx, Fraction(0)) - Fraction(q_nk * (1 << (2 * k)))
                    d_row = {col: val for col, val in d_row.items() if val != 0}
                    return ("eq", d_row)
            return None

        return _eval_sparse_farkas(resolve_row, dual_u, prob_id=f"{prob.get('id', '')}:{label}")

    def verify_tree_node(gc: int, qc: int, ym: str, node: Dict[str, Any], path_cuts: List[Tuple[str, str, int]], label: str) -> Tuple[bool, int]:
        ntype = node.get("type")
        if ntype == "leaf":
            leaf_cuts_raw = node.get("cuts", [])
            leaf_cuts = [(c["var_id"], c["op"], int(c["rhs"])) for c in leaf_cuts_raw]
            if leaf_cuts != path_cuts:
                raise ValueError(f"Leaf cuts mismatch in {label}: {leaf_cuts} != {path_cuts}")
            ok, msg = verify_branch_leaf(gc, qc, ym, node["dual_u"], path_cuts, label)
            if not ok:
                raise ValueError(msg)
            return True, 1
        if ntype == "split":
            var_id = node["var_id"]
            sval = int(node["split_val"])
            ok_l, nl = verify_tree_node(gc, qc, ym, node["le_branch"], path_cuts + [(var_id, "<=", sval)], f"{label}.L")
            ok_r, nr = verify_tree_node(gc, qc, ym, node["gt_branch"], path_cuts + [(var_id, ">=", sval + 1)], f"{label}.R")
            return (ok_l and ok_r), (nl + nr)
        raise ValueError(f"Unknown branch_tree node type '{ntype}' in {label}")

    # Support either direct dual_u (without branch splitting) OR full outer_branches list
    if "outer_branches" not in cert:
        return False, "rxry_split_lp requires exhaustive outer_branches covering all algebraic (global_case, qy_case, yu_mode)"

    seen_branches: set[Tuple[int, int, str]] = set()
    total_leaves = 0
    for ob in cert["outer_branches"]:
        gc = int(ob.get("global_case", next(iter(gc_consts.keys())) if len(gc_consts) == 1 else -1))
        qc = int(ob["qy_case"])
        ym = ob["yu_mode"]
        if (gc, qc, ym) not in required_branches:
            return False, f"Invalid or pruned outer branch {(gc, qc, ym)}"
        if (gc, qc, ym) in seen_branches:
            return False, f"Duplicate outer branch {(gc, qc, ym)}"
        seen_branches.add((gc, qc, ym))
        try:
            ok_tree, nleaves = verify_tree_node(gc, qc, ym, ob["branch_tree"], [], f"gc{gc}_qy{qc}_{ym}")
            if not ok_tree:
                return False, f"Tree verification failed for {(gc, qc, ym)}"
        except ValueError as exc:
            return False, str(exc)
        total_leaves += nleaves

    if seen_branches != required_branches:
        missing = sorted(required_branches - seen_branches)
        return False, f"Incomplete outer_branches: missing {missing}"

    return True, f"PASS rxry_split_lp ({prob.get('id', '')}, {len(seen_branches)} outer branches, {total_leaves} exact Farkas leaves)"


def _check_upper_bound_novelty(prob: Dict[str, Any], allow_baseline_tie: bool) -> Tuple[bool, str]:
    q = int(prob["q"])
    n = int(prob["n"])
    d = int(prob["d"])
    is_errata = bool(prob.get("is_errata", False))
    k: Optional[int] = None
    if "k" in prob:
        k = int(prob["k"])
    elif "K_dim" in prob:
        kd = int(prob["K_dim"])
        if q == 2 and kd >= 1 and (kd & (kd - 1)) == 0:
            k = kd.bit_length() - 1
        else:
            bounds = load_huber_sdp_bounds()
            if (n, d) in bounds:
                kL, kU = bounds[(n, d)]
                if kd <= kL:
                    return False, f"IMPOSSIBLE REFUTATION: K={kd} <= Huber lower bound {kL} for ({n},{d})"
                if not allow_baseline_tie and not is_errata and kd > kU:
                    return False, f"NOT AN IMPROVEMENT: K={kd} > Huber upper bound {kU} for ({n},{d})"
            return True, "Non-power-of-2 K_dim Huber bound check passed"
    if k is not None:
        cell = load_codetables_cell(q, n, k)
        if cell is not None:
            if d <= int(cell["dL"]):
                return False, f"IMPOSSIBLE REFUTATION: d={d} <= codetables dL={cell['dL']} for [[{n},{k}]]_{q}"
            if not allow_baseline_tie and not is_errata and d > int(cell["dU"]):
                return False, f"NOT AN IMPROVEMENT: d={d} > codetables dU={cell['dU']} for [[{n},{k}]]_{q}"
        if not allow_baseline_tie:
            ok_ov, msg_ov = check_arxiv_overlap("upper_bound", q, n, k, d, is_errata=is_errata)
            if not ok_ov:
                return False, msg_ov
    return True, "Upper bound novelty check passed"


def verify_farkas_cert(cert: Dict[str, Any], allow_baseline_tie: bool = False) -> Tuple[bool, str]:
    prob = cert["problem"]
    ok_nov, msg_nov = _check_upper_bound_novelty(prob, allow_baseline_tie=allow_baseline_tie)
    if not ok_nov:
        return False, msg_nov
    system_kind = prob.get("system", "macwilliams_shadow")
    if system_kind == "macwilliams_shadow":
        try:
            resolver, _ = build_macwilliams_shadow_resolver(prob)
        except ValueError as exc:
            return False, str(exc)
        return _eval_sparse_farkas(resolver, cert["dual_u"], prob_id=str(prob.get("id", "")))
    if system_kind == "hxrx_split_lp":
        try:
            resolver, _ = build_hxrx_split_lp_resolver(prob)
        except ValueError as exc:
            return False, str(exc)
        return _eval_sparse_farkas(resolver, cert["dual_u"], prob_id=str(prob.get("id", "")))
    if system_kind == "rxry_split_lp":
        return verify_rxry_split_lp_cert(cert)
    return False, f"Unsupported Farkas system '{system_kind}'"


# ---------------------------------------------------------------------------
# 6. Exact Rational LDL^T & Terwilliger SDP Verifier
# ---------------------------------------------------------------------------

def _comb_table(max_n: int) -> List[List[int]]:
    C = [[0] * (max_n + 1) for _ in range(max_n + 1)]
    for i in range(max_n + 1):
        C[i][0] = 1
        for j in range(1, i + 1):
            C[i][j] = C[i - 1][j - 1] + C[i - 1][j]
    return C


def gamma_exact(n: int, qp: int, i: int, j: int, t: int, p: int, C: Optional[List[List[int]]] = None) -> int:
    if p < 0 or t < p or i < t or j < t or i + j - t > n:
        return 0
    if C is None:
        num = ((qp - 1) ** (i + j - t)) * ((qp - 2) ** (t - p)) * math.factorial(n)
        den = (math.factorial(p) * math.factorial(t - p) * math.factorial(i - t)
               * math.factorial(j - t) * math.factorial(n - i - j + t))
        return num // den
    # Multinomial: C(n, i+j-t) * C(i+j-t, t) * C(t, p) * C(i+j-2t, i-t)
    # Verify: n! / (n-i-j+t)! (i+j-t)! * (i+j-t)! / (t! (i+j-2t)!) * t! / (p! (t-p)!) * (i+j-2t)! / ((i-t)! (j-t)!)
    mult = C[n][i + j - t] * C[i + j - t][t] * C[t][p] * C[i + j - 2 * t][i - t]
    return ((qp - 1) ** (i + j - t)) * ((qp - 2) ** (t - p)) * mult


def beta_exact(m: int, t: int, i: int, j: int, k: int, C: Optional[List[List[int]]] = None) -> int:
    lo = max(t, k)
    hi = min(i, j, m - k)
    tot = 0
    comb_fn = (lambda a, b: C[a][b]) if C is not None else math.comb
    for u in range(lo, hi + 1):
        term = comb_fn(u, t) * comb_fn(m - 2 * k, m - k - u) * comb_fn(m - k - u, i - u) * comb_fn(m - k - u, j - u)
        tot += -term if ((t - u) & 1) else term
    return tot


def tilde_alpha_exact(n: int, qp: int, i: int, j: int, t: int, p: int, a: int, k: int, C: Optional[List[List[int]]] = None) -> Fraction:
    if t < a or i < k or j < k or i > n + a - k or j > n + a - k:
        return Fraction(0)
    b = beta_exact(n - a, t - a, i - a, j - a, k - a, C)
    if b == 0:
        return Fraction(0)
    comb_fn = (lambda x, y: C[x][y]) if C is not None else math.comb
    s = 0
    g_lo = max(0, p - (t - a))
    g_hi = min(p, a)
    for g in range(g_lo, g_hi + 1):
        term = comb_fn(a, g) * comb_fn(t - a, p - g) * ((qp - 2) ** (t - a - p + g))
        s += -term if ((a - g) & 1) else term
    if s == 0:
        return Fraction(0)
    pw = (i // 2) + (j // 2) - t
    if pw >= 0:
        return Fraction(b * s * ((qp - 1) ** pw))
    return Fraction(b * s, (qp - 1) ** (-pw))


def verify_ldlt_block(Y_mat: List[List[Fraction]], L_mat: List[List[Fraction]], D_vec: List[Fraction]) -> Tuple[bool, str]:
    """Verify Y == L * diag(D) * L^T identically in Q, with L unit lower triangular and D >= 0."""
    m = len(Y_mat)
    if len(L_mat) != m or len(D_vec) != m:
        return False, "LDL^T dimension mismatch"
    for i in range(m):
        if len(Y_mat[i]) != m or len(L_mat[i]) != m:
            return False, "Non-square matrix in LDL^T"
        if D_vec[i] < 0:
            return False, f"Negative diagonal D[{i}] = {D_vec[i]}"
        if L_mat[i][i] != 1:
            return False, f"L[{i}][{i}] = {L_mat[i][i]} != 1"
        for j in range(i + 1, m):
            if L_mat[i][j] != 0:
                return False, f"L[{i}][{j}] = {L_mat[i][j]} != 0 (not lower triangular)"
    for i in range(m):
        for j in range(i, m):
            val = sum(L_mat[i][k] * D_vec[k] * L_mat[j][k] for k in range(min(i, j) + 1))
            if val != Y_mat[i][j] or val != Y_mat[j][i]:
                return False, f"LDL^T mismatch at ({i},{j}): got {val}, expected {Y_mat[i][j]}"
    return True, f"LDL^T exact ({m}x{m})"


def _verify_munne_huber_sdp(cert: Dict[str, Any], prob: Dict[str, Any], variant: str, parsed_blocks: List[Tuple[Dict[str, Any], List[List[Fraction]]]]) -> Tuple[bool, str]:
    """Exact Q dual verification for munne_huber_general / munne_huber_pure."""
    if variant == "munne_huber_self_dual":
        return False, "munne_huber_self_dual blocked (BUG G sign bug); use munne_huber_pure with K_dim=1"
    is_pure = (variant == "munne_huber_pure")
    if int(prob["q"]) != 2:
        return False, f"{variant} requires q=2"
    n = int(prob["n"])
    delta = int(prob["d"])
    K_dim = int(prob["K_dim"]) if "K_dim" in prob else (1 << int(prob["k"]))
    C_tab = _comb_table(n)

    scalars = cert.get("scalars", {})
    if "C" not in scalars or "Q" not in scalars:
        return False, f"{variant} missing scalars.C or scalars.Q"
    C_vec = [parse_frac(x) for x in scalars["C"]]
    Q_vec = [parse_frac(x) for x in scalars["Q"]]
    if len(C_vec) != delta or len(Q_vec) != n + 1:
        return False, f"Invalid C/Q lengths ({len(C_vec)}, {len(Q_vec)}) for delta={delta}, n={n}"
    if Q_vec[0] != 0:
        return False, f"Q[0] must be 0, got {Q_vec[0]}"
    if is_pure:
        for q_i in range(delta):
            if Q_vec[q_i] != 0:
                return False, f"munne_huber_pure requires Q[{q_i}] == 0, got {Q_vec[q_i]}"

    pri_blocks: Dict[Tuple[int, int], Tuple[List[int], List[List[Fraction]]]] = {}
    for blk, Y_mat in parsed_blocks:
        if blk.get("kind", "primary") != "primary":
            return False, f"{variant} only accepts primary blocks, got {blk.get('kind')}"
        a, k = int(blk["a"]), int(blk["k"])
        full_idxs = list(range(k, n + a - k + 1))
        if list(blk["indices"]) != full_idxs:
            return False, f"Block {blk.get('id')} indices mismatch"
        if (a, k) in pri_blocks:
            return False, f"Duplicate block (a={a}, k={k})"
        pri_blocks[(a, k)] = (full_idxs, Y_mat)

    def y_val(i: int, j: int, t: int, p: int) -> Fraction:
        g = gamma_exact(n, 4, i, j, t, p, C_tab)
        if g == 0:
            raise ValueError(f"Invalid (i,j,t,p)={(i,j,t,p)}")
        tot = Fraction(0)
        for (a, k), (_, Y_mat) in pri_blocks.items():
            if t < a or i < k or j < k or i > n + a - k or j > n + a - k:
                continue
            ta = tilde_alpha_exact(n, 4, i, j, t, p, a, k, C_tab)
            if ta != 0:
                tot += ta * Y_mat[i - k][j - k]
        return tot / g

    D_vec = [
        Fraction(sum(krawtchouk(4, n, j, i) * C_vec[j] for j in range(delta)), 1 << n)
        for i in range(n + 1)
    ]

    two_n_K = Fraction(1 << n, K_dim) - 2
    for i in range(1, n + 1):
        lhs = two_n_K * Q_vec[i] - (
            2 * y_val(i, 0, 0, 0) + y_val(i, i, i, i) - K_dim * D_vec[i] + (C_vec[i] if i < delta else 0)
        )
        if lhs != 0:
            return False, f"{variant} weight-{i} residual = {lhs} != 0"

    orbits: Dict[Tuple[int, Tuple[int, int, int]], List[Tuple[int, int, int, int, int]]] = {}
    a1_min = delta if is_pure else 1
    for i in range(1, n + 1):
        for j in range(1, n + 1):
            for t in range(max(0, i + j - n), min(i, j) + 1):
                for p in range(t + 1):
                    if (t - p) % 2 == 0:
                        m_wt = i + j - t - p
                        tr = tuple(sorted((i, j, m_wt)))
                        if tr[0] >= a1_min:
                            orbits.setdefault((t - p, (tr[0], tr[1], tr[2])), []).append((i, j, t, p, m_wt))
    for orb_key, tup_list in orbits.items():
        s_orb = sum(y_val(i, j, t, p) + Q_vec[m_wt] for (i, j, t, p, m_wt) in tup_list)
        if s_orb != 0:
            return False, f"{variant} orbit {orb_key} residual = {s_orb} != 0"

    alpha_calc = (K_dim * D_vec[0] - C_vec[0]) - y_val(0, 0, 0, 0)
    if alpha_calc <= 0:
        return False, f"{variant} dual objective alpha={alpha_calc} <= 0"
    alpha_cert = parse_frac(cert["dual_objective_alpha"])
    if alpha_calc != alpha_cert:
        return False, f"{variant} alpha mismatch: calc={alpha_calc}, cert={alpha_cert}"
    return True, f"PASS SDP {variant} ({prob.get('id', '')}, alpha={alpha_calc}, {len(pri_blocks)} blocks)"


def _verify_conditioned_or_gst_sdp(cert: Dict[str, Any], prob: Dict[str, Any], variant: str, parsed_blocks: List[Tuple[Dict[str, Any], List[List[Fraction]]]]) -> Tuple[bool, str]:
    """Exact Q dual linear-residual & objective verifier for conditioned_t1/t2 and gst_q3/q4."""
    q = int(prob["q"])
    n = int(prob["n"])
    k = int(prob["k"])
    d = int(prob["d"])
    qp = q * q
    q_nk = q ** (n - k)
    fixed_A = prob.get("fixed_A")
    C_tab = _comb_table(n)

    if variant in ("conditioned_t1", "conditioned_t2") and q != 2:
        return False, f"{variant} requires q=2"
    if variant == "gst_q3" and q != 3:
        return False, "gst_q3 requires q=3"
    if variant == "gst_q4" and q != 4:
        return False, "gst_q4 requires q=4"
    if variant == "conditioned_t1" and fixed_A is None:
        return False, "conditioned_t1 requires fixed_A"

    # Optional verified fixed weights / proven zero weights for primary compression
    if fixed_A is not None:
        if len(fixed_A) != n + 1 or int(fixed_A[0]) != 1:
            return False, "Invalid fixed_A"
        fixed_A_int = [int(x) for x in fixed_A]
        fixed_B_int = [
            sum(krawtchouk(qp, n, j, i) * fixed_A_int[i] for i in range(n + 1)) // q_nk
            for j in range(n + 1)
        ]
        prov_zero = {i for i in range(1, n + 1) if fixed_A_int[i] == 0}
        is_pure = all(fixed_A_int[i] == 0 for i in range(1, d))
    else:
        ok_z, z_info = _infer_verified_zero_A(prob, allow_sub_cuts=True)
        if not ok_z:
            return False, str(z_info)
        prov_zero, is_pure = z_info
        # Exact proven zero weights for [[14,0,7]]_3 self-dual
        if (q, n, k, d) == (3, 14, 0, 7):
            prov_zero |= {1, 2, 3, 4, 5, 6}
        fixed_A_int = None
        fixed_B_int = None

    # Canonical variable indexing:
    # ("x", i, j, t, p), optionally ("y", i,j,t,p), ("z", i,j,t,p), and ("A", w) for 1..n if unfixed.
    def add_coeff(vec: Dict[Any, Fraction], key: Any, val: Fraction) -> None:
        if val == 0:
            return
        nv = vec.get(key, Fraction(0)) + val
        if nv == 0:
            vec.pop(key, None)
        else:
            vec[key] = nv

    tot: Dict[Any, Fraction] = {}  # total weak-duality linear form; key="CONST" for constant 1

    # 1. PSD block traces <tilde_Y^{(b)}, tilde_R^{(b)}(v)>
    seen_blk_keys: set[Tuple[str, int, int]] = set()
    for blk, Y_mat in parsed_blocks:
        kind = blk.get("kind", "primary")
        a, bk = int(blk["a"]), int(blk["k"])
        if not (0 <= a <= bk <= (n + a) // 2):
            return False, f"Out-of-range block (a={a}, k={bk})"
        if (kind, a, bk) in seen_blk_keys:
            return False, f"Duplicate PSD block {(kind, a, bk)}"
        seen_blk_keys.add((kind, a, bk))

        full_idxs = list(range(bk, n + a - bk + 1))
        idxs = [int(x) for x in blk["indices"]]
        if len(set(idxs)) != len(idxs) or idxs != sorted(idxs) or not set(idxs).issubset(full_idxs):
            return False, f"Invalid indices in block {blk.get('id')}"

        if kind == "primary":
            # Only weights proven zero may be omitted from primary block
            dropped = set(full_idxs) - set(idxs)
            if not dropped.issubset(prov_zero):
                return False, f"Primary block {blk.get('id')} drops non-zero weights {sorted(dropped - prov_zero)}"
            if len(Y_mat) != len(idxs):
                return False, f"Primary block {blk.get('id')} size mismatch"
        elif kind in ("complement", "comp_x", "comp_y"):
            if idxs != full_idxs or len(Y_mat) != len(full_idxs):
                return False, f"Complement block {blk.get('id')} must keep full indices {full_idxs}"
        elif kind == "joint_primary":
            if variant != "conditioned_t2" or idxs != full_idxs or len(Y_mat) != 2 * len(full_idxs):
                return False, f"Joint block {blk.get('id')} must keep 2*len(full_idxs)"
        else:
            return False, f"Unknown block kind '{kind}'"

        m_sz = len(idxs)
        for ri in range(m_sz):
            i = idxs[ri]
            for ci in range(ri, m_sz):
                j = idxs[ci]
                mult_sym = 1 if ri == ci else 2
                if kind == "primary":
                    yv = Y_mat[ri][ci] * mult_sym
                    if yv == 0:
                        continue
                    for t in range(max(a, i + j - n), min(i, j) + 1):
                        for p in range(t + 1):
                            if i + j - t - p < 0 or i + j - t > n:
                                continue
                            ta = tilde_alpha_exact(n, qp, i, j, t, p, a, bk, C_tab)
                            if ta != 0:
                                add_coeff(tot, ("x", i, j, t, p), yv * ta)
                elif kind in ("complement", "comp_x", "comp_y"):
                    yv = Y_mat[ri][ci] * mult_sym
                    if yv == 0:
                        continue
                    fam = "y" if kind == "comp_y" else "x"
                    for t in range(max(a, i + j - n), min(i, j) + 1):
                        for p in range(t + 1):
                            m_wt = i + j - t - p
                            if m_wt < 0 or i + j - t > n:
                                continue
                            ta = tilde_alpha_exact(n, qp, i, j, t, p, a, bk, C_tab)
                            if ta != 0:
                                coef = yv * ta
                                add_coeff(tot, (fam, m_wt, 0, 0, 0), coef)
                                add_coeff(tot, (fam, i, j, t, p), -coef)
                elif kind == "joint_primary":
                    # Top-left -> x, bottom-right -> y, off-diag -> z (symmetrized by 2)
                    y_xx = Y_mat[ri][ci] * mult_sym
                    y_yy = Y_mat[m_sz + ri][m_sz + ci] * mult_sym
                    # Wait: < [[Y_xx, Y_xz], [Y_xz^T, Y_yy]], [[R(x), R(z)], [R(z)^T, R(y)]] >
                    # For (ri, ci), R(x)_{ri, ci} = R(x)_{ci, ri}; R(z)_{ri, ci} = sum ta(i,j,...) z^{t,p}_{i,j}
                    # Note R(z) need not be symmetric in (ri, ci), so off-diag contributes 2*(Y_{ri, m+ci} R(z)_{ri,ci} + (if ri!=ci: Y_{ci, m+ri} R(z)_{ci,ri}))!
                    y_z_ij = 2 * Y_mat[ri][m_sz + ci]
                    y_z_ji = 2 * Y_mat[ci][m_sz + ri] if ri != ci else Fraction(0)
                    if y_xx == 0 and y_yy == 0 and y_z_ij == 0 and y_z_ji == 0:
                        continue
                    for t in range(max(a, i + j - n), min(i, j) + 1):
                        for p in range(t + 1):
                            if i + j - t - p < 0 or i + j - t > n:
                                continue
                            ta = tilde_alpha_exact(n, qp, i, j, t, p, a, bk, C_tab)
                            if ta == 0:
                                continue
                            if y_xx != 0:
                                add_coeff(tot, ("x", i, j, t, p), y_xx * ta)
                            if y_yy != 0:
                                add_coeff(tot, ("y", i, j, t, p), y_yy * ta)
                            if y_z_ij != 0:
                                add_coeff(tot, ("z", i, j, t, p), y_z_ij * ta)
                            if y_z_ji != 0:
                                # tilde_alpha(j, i, t, p, a, bk) has same values!
                                add_coeff(tot, ("z", j, i, t, p), tilde_alpha_exact(n, qp, j, i, t, p, a, bk, C_tab) * y_z_ji)

    # Helper to add A_w or fixed_A[w] cleanly
    def add_A_term(w: int, coef: Fraction) -> None:
        if w == 0:
            add_coeff(tot, "CONST", coef)
        elif fixed_A_int is not None:
            add_coeff(tot, "CONST", coef * fixed_A_int[w])
        else:
            add_coeff(tot, ("A", w), coef)

    def add_B_term(j: int, coef: Fraction) -> None:
        if fixed_B_int is not None:
            add_coeff(tot, "CONST", coef * fixed_B_int[j])
        else:
            add_coeff(tot, "CONST", coef * Fraction(krawtchouk(qp, n, j, 0), q_nk))
            for w in range(1, n + 1):
                add_coeff(tot, ("A", w), coef * Fraction(krawtchouk(qp, n, j, w), q_nk))

    def valid_itp(i: int, j: int, t: int, p: int) -> bool:
        return 0 <= p <= t <= i <= n and t <= j <= n and i + j - t <= n and i + j - t - p >= 0

    def valid_fam(fam: str) -> bool:
        return fam == "x" or (variant == "conditioned_t2" and fam in ("y", "z"))

    # Exact [[14,0,7]]_3 affine relations from docs/theory_bounds.md §1.2.E
    sd14_coeffs: Dict[int, Tuple[int, int]] = {
        7: (920928, -1),
        8: (-6422472, 7),
        9: (19355504, -21),
        10: (-31944192, 35),
        11: (32826528, -35),
        12: (-17998512, 21),
        13: (8045184, -7),
    }

    scalars = cert.get("scalars", {})
    nu_eq = scalars.get("nu_eq", {})
    nu_ub = scalars.get("nu_ub", {})

    # 2. Equalities nu_eq (free rational multipliers)
    for rid, rval in nu_eq.items():
        u = parse_frac(rval)
        if u == 0:
            continue
        if rid.startswith("x00_") or rid.startswith("y00_") or rid.startswith("z00_"):
            fam = rid[0]
            i = int(rid[4:])
            if not valid_fam(fam) or not (0 <= i <= n):
                return False, f"Invalid row_id '{rid}'"
            g0 = gamma_exact(n, qp, i, 0, 0, 0, C_tab)
            add_coeff(tot, (fam, i, 0, 0, 0), u)
            if fam == "y":
                add_B_term(i, -u / g0)
            else:
                add_A_term(i, -u / g0)
        elif rid.startswith("z0j_"):
            if variant != "conditioned_t2":
                return False, f"Invalid row_id '{rid}' for {variant}"
            j = int(rid[4:])
            if not (0 <= j <= n):
                return False, f"Invalid row_id '{rid}'"
            g0 = gamma_exact(n, qp, 0, j, 0, 0, C_tab)
            add_coeff(tot, ("z", 0, j, 0, 0), u)
            add_B_term(j, -u / g0)
        elif rid.startswith("tpo_zero_") or rid.startswith("t2_z_tpo_zero_"):
            is_z = rid.startswith("t2_z_tpo_zero_")
            if is_z and variant != "conditioned_t2":
                return False, f"Invalid row_id '{rid}'"
            if (not is_z) and q != 2:
                return False, f"tpo_zero forbidden for nonbinary {variant}"
            parts = rid.split("_")
            i, j, t, p = map(int, parts[-4:])
            if not valid_itp(i, j, t, p) or (t - p) % 2 != 1:
                return False, f"Invalid odd-(t-p) row '{rid}'"
            add_coeff(tot, ("z" if is_z else "x", i, j, t, p), u)
        elif rid.startswith("sym_s3_"):
            if q != 2:
                return False, f"sym_s3 forbidden for nonbinary {variant}"
            m_re = re.fullmatch(r"sym_s3_(\d+)_(\d+)_(\d+)_(\d+)_to_(\d+)_(\d+)_(\d+)_(\d+)", rid)
            if not m_re:
                return False, f"Malformed sym_s3 row '{rid}'"
            i, j, t, p, ip, jp, tp, pp = map(int, m_re.groups())
            if not (valid_itp(i, j, t, p) and valid_itp(ip, jp, tp, pp)):
                return False, f"Invalid indices in '{rid}'"
            if (t - p) % 2 != 0 or (t - p) != (tp - pp):
                return False, f"Invalid (t-p) in '{rid}'"
            tr1 = tuple(sorted((i, j, i + j - t - p)))
            tr2 = tuple(sorted((ip, jp, ip + jp - tp - pp)))
            if tr1 != tr2:
                return False, f"Not an S3 orbit in '{rid}'"
            add_coeff(tot, ("x", i, j, t, p), u)
            add_coeff(tot, ("x", ip, jp, tp, pp), -u)
        elif rid.startswith("sym_tr_"):
            i, j, t, p = map(int, rid[7:].split("_"))
            if not valid_itp(i, j, t, p) or i == j:
                return False, f"Invalid sym_tr row '{rid}'"
            add_coeff(tot, ("x", i, j, t, p), u)
            add_coeff(tot, ("x", j, i, t, p), -u)
        elif rid.startswith("gst_s3sum_"):
            m_re = re.fullmatch(r"gst_s3sum_(\d+)_(\d+)_(\d+)_to_(\d+)_(\d+)_(\d+)", rid)
            if not m_re or variant not in ("gst_q3", "gst_q4"):
                return False, f"Invalid gst_s3sum row '{rid}'"
            i1, j1, m1, i2, j2, m2 = map(int, m_re.groups())
            if tuple(sorted((i1, j1, m1))) != tuple(sorted((i2, j2, m2))):
                return False, f"Not an S3 permutation in '{rid}'"
            for t in range(min(i1, j1) + 1):
                p = i1 + j1 - m1 - t
                if valid_itp(i1, j1, t, p):
                    add_coeff(tot, ("x", i1, j1, t, p), u * gamma_exact(n, qp, i1, j1, t, p, C_tab))
            for t in range(min(i2, j2) + 1):
                p = i2 + j2 - m2 - t
                if valid_itp(i2, j2, t, p):
                    add_coeff(tot, ("x", i2, j2, t, p), -u * gamma_exact(n, qp, i2, j2, t, p, C_tab))
        elif rid.startswith("marg_") or rid.startswith("t2_z_marg_") or rid.startswith("t2_y_marg_"):
            if rid.startswith("t2_z_marg_"):
                fam, m_wt = "z", int(rid[10:])
            elif rid.startswith("t2_y_marg_"):
                fam, m_wt = "y", int(rid[10:])
            else:
                fam, m_wt = "x", int(rid[5:])
            if not valid_fam(fam) or not (0 <= m_wt <= n):
                return False, f"Invalid marginal row '{rid}'"
            for i in range(n + 1):
                for j in range(n + 1):
                    for t in range(max(0, i + j - n), min(i, j) + 1):
                        p = i + j - m_wt - t
                        if 0 <= p <= t:
                            add_coeff(tot, (fam, i, j, t, p), u * gamma_exact(n, qp, i, j, t, p, C_tab))
            if fam == "x":
                add_A_term(m_wt, -u * q_nk)
            elif fam == "z":
                add_B_term(m_wt, -u * q_nk)
            else:
                add_B_term(m_wt, -u * (q ** (n + k)))
        elif rid == "a1_zero" and fixed_A_int is None:
            cell = load_codetables_cell(q, n - 1, k)
            if cell is None or int(cell["dU"]) >= d:
                return False, "Unproven a1_zero (codetables dU(n-1,k) >= d)"
            add_A_term(1, u)
        elif rid.startswith("sd_14_link_") and fixed_A_int is None:
            if (q, n, k, d) != (3, 14, 0, 7):
                return False, f"sd_14_link only valid for [[14,0,7]]_3"
            w = int(rid[11:])
            if w not in sd14_coeffs:
                return False, f"Invalid sd_14_link weight {w}"
            c0, c14 = sd14_coeffs[w]
            add_A_term(w, u)
            add_coeff(tot, "CONST", -u * c0)
            add_A_term(14, -u * c14)
        elif rid.startswith("kl_eq_") and fixed_A_int is None:
            j = int(rid[6:])
            if not (0 <= j < d):
                return False, f"Invalid kl_eq weight {j}"
            add_B_term(j, u)
            add_A_term(j, -u)
        else:
            return False, f"Unknown or disallowed nu_eq row_id '{rid}'"

    # 3. Inequalities nu_ub (>= 0 strictly enforced!)
    for rid, rval in nu_ub.items():
        u = parse_frac(rval)
        if u < 0:
            return False, f"Negative nu_ub multiplier {u} on '{rid}'"
        if u == 0:
            continue
        if rid.startswith("box_lb_"):
            i, j, t, p = map(int, rid[7:].split("_"))
            if not valid_itp(i, j, t, p):
                return False, f"Invalid box_lb '{rid}'"
            add_coeff(tot, ("x", i, j, t, p), u)
        elif rid.startswith("box_ub_i_") or rid.startswith("box_ub_j_") or rid.startswith("box_ub_m_"):
            which = rid[7]
            i, j, t, p = map(int, rid[9:].split("_"))
            if not valid_itp(i, j, t, p):
                return False, f"Invalid box_ub '{rid}'"
            w_ref = i if which == "i" else (j if which == "j" else (i + j - t - p))
            add_coeff(tot, ("x", w_ref, 0, 0, 0), u)
            add_coeff(tot, ("x", i, j, t, p), -u)
        elif rid.startswith("t2_inc_xz_") or rid.startswith("t2_inc_zy_"):
            if variant != "conditioned_t2":
                return False, f"Invalid t2 row '{rid}'"
            is_xz = rid.startswith("t2_inc_xz_")
            i, j, t, p = map(int, rid[10:].split("_"))
            if not valid_itp(i, j, t, p):
                return False, f"Invalid t2 inclusion '{rid}'"
            hi, lo = ("z", "x") if is_xz else ("y", "z")
            add_coeff(tot, (hi, i, j, t, p), u)
            add_coeff(tot, (lo, i, j, t, p), -u)
        elif rid.startswith("kl_ge_") and fixed_A_int is None:
            j = int(rid[6:])
            if not (d <= j <= n):
                return False, f"Invalid kl_ge weight {j}"
            add_B_term(j, u)
            add_A_term(j, -u)
        elif rid.startswith("shadow_") and fixed_A_int is None:
            j = int(rid[7:])
            if not (0 <= j <= n):
                return False, f"Invalid shadow weight {j}"
            add_A_term(0, u * Fraction(krawtchouk(qp, n, j, 0), q_nk))
            for w in range(1, n + 1):
                add_A_term(w, u * Fraction((-1) ** w, (q - 1) ** w) * Fraction(krawtchouk(qp, n, j, w), q_nk))
        elif rid.startswith("q3_anti_"):
            if variant != "gst_q3":
                return False, f"q3_anti forbidden in {variant}"
            i = int(rid[8:])
            if not (1 <= i <= n):
                return False, f"Invalid q3_anti weight {i}"
            add_coeff(tot, ("x", i, i, i, 0), u * gamma_exact(n, qp, i, i, i, 0, C_tab))
            add_A_term(i, -u)
        elif rid == "sd_a14_lb" and (q, n, k, d) == (3, 14, 0, 7) and fixed_A_int is None:
            add_A_term(14, u)
            add_coeff(tot, "CONST", -u * 919104)
        elif rid == "sd_a14_ub" and (q, n, k, d) == (3, 14, 0, 7) and fixed_A_int is None:
            add_coeff(tot, "CONST", u * 920928)
            add_A_term(14, -u)
        else:
            return False, f"Unknown or disallowed nu_ub row_id '{rid}'"

    const_term = tot.pop("CONST", Fraction(0))
    # Verify ALL primal variable coefficients canceled identically to zero!
    for key, val in tot.items():
        if val != 0:
            return False, f"Nonzero dual equality residual at var={key}: {val}"

    alpha_calc = -const_term
    if alpha_calc <= 0:
        return False, f"SDP dual objective alpha={alpha_calc} <= 0 (no contradiction)"
    alpha_cert = parse_frac(cert["dual_objective_alpha"])
    if alpha_calc != alpha_cert:
        return False, f"SDP alpha mismatch: calc={alpha_calc}, cert={alpha_cert}"
    return True, f"PASS SDP {variant} ({prob.get('id', '')}, alpha={alpha_calc}, {len(parsed_blocks)} blocks)"


def verify_sdp_cert(cert: Dict[str, Any], allow_baseline_tie: bool = False) -> Tuple[bool, str]:
    prob = cert["problem"]
    ok_nov, msg_nov = _check_upper_bound_novelty(prob, allow_baseline_tie=allow_baseline_tie)
    if not ok_nov:
        return False, msg_nov
    blocks = cert.get("ldlt_blocks", [])
    if not blocks:
        return False, "Missing ldlt_blocks"
    parsed_blocks: List[Tuple[Dict[str, Any], List[List[Fraction]]]] = []
    for blk in blocks:
        Y_mat = [[parse_frac(x) for x in row] for row in blk["Y"]]
        L_mat = [[parse_frac(x) for x in row] for row in blk["L"]]
        D_vec = [parse_frac(x) for x in blk["D"]]
        ok, msg = verify_ldlt_block(Y_mat, L_mat, D_vec)
        if not ok:
            return False, f"Block {blk.get('id')}: {msg}"
        parsed_blocks.append((blk, Y_mat))

    variant = prob.get("variant")
    if variant in ("munne_huber_general", "munne_huber_pure", "munne_huber_self_dual"):
        return _verify_munne_huber_sdp(cert, prob, variant, parsed_blocks)
    if variant in ("conditioned_t1", "conditioned_t2", "gst_q3", "gst_q4"):
        return _verify_conditioned_or_gst_sdp(cert, prob, variant, parsed_blocks)
    return False, f"Unknown SDP variant '{variant}'"


# ---------------------------------------------------------------------------
# 7. CLI & Manifest Management
# ---------------------------------------------------------------------------

def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_certificate_file(path: Path, allow_baseline_tie: bool = False) -> Tuple[bool, str]:
    with open(path) as f:
        cert = json.load(f)
    ctype = cert.get("certificate_type")
    if ctype is None:
        # Infer from filename or keys
        if "stabilizer_matrix" in cert or "stabilizer_matrix_fq" in cert:
            ctype = "stabilizer"
        elif "graph_adjacency" in cert and "codewords" in cert:
            ctype = "cws"
        elif "dual_u" in cert:
            ctype = "farkas"
        elif "ldlt_blocks" in cert:
            ctype = "sdp"
    if ctype == "stabilizer":
        return verify_stabilizer_cert(cert, allow_baseline_tie=allow_baseline_tie)
    if ctype == "cws":
        return verify_cws_cert(cert, allow_baseline_tie=allow_baseline_tie)
    if ctype == "farkas":
        return verify_farkas_cert(cert, allow_baseline_tie=allow_baseline_tie)
    if ctype == "sdp":
        return verify_sdp_cert(cert, allow_baseline_tie=allow_baseline_tie)
    return False, f"Unknown certificate_type '{ctype}' in {path.name}"


def update_sha_manifest() -> None:
    entries = []
    for p in sorted(CERT_DIR.glob("*.json")):
        entries.append(f"{sha256_file(p)}  {p.name}")
    SHA_MANIFEST.write_text("\n".join(entries) + ("\n" if entries else ""))


def verify_all_promoted() -> int:
    if not SHA_MANIFEST.exists():
        print("FAIL: Missing certificates/SHA256SUMS.txt", file=sys.stderr)
        return 1
    manifest: Dict[str, str] = {}
    for line in SHA_MANIFEST.read_text().splitlines():
        line = line.strip()
        if not line:
            continue
        digest, fname = line.split(None, 1)
        manifest[fname.strip()] = digest.strip()

    disk_jsons = {p.name: p for p in sorted(CERT_DIR.glob("*.json"))}
    if set(disk_jsons.keys()) != set(manifest.keys()):
        missing = set(manifest.keys()) - set(disk_jsons.keys())
        extra = set(disk_jsons.keys()) - set(manifest.keys())
        print(f"FAIL: SHA256SUMS mismatch missing={missing}, unlisted={extra}", file=sys.stderr)
        return 1

    all_ok = True
    for fname, p in disk_jsons.items():
        actual_sha = sha256_file(p)
        if actual_sha != manifest[fname]:
            print(f"FAIL: SHA256 mismatch for {fname}: got {actual_sha}, expected {manifest[fname]}", file=sys.stderr)
            all_ok = False
            continue
        ok, msg = verify_certificate_file(p)
        print(f"[{fname}] {msg}")
        if not ok:
            all_ok = False
    return 0 if all_ok else 1


def main() -> int:
    ap = argparse.ArgumentParser(description="Clean-room QEC certificate verifier")
    ap.add_argument("--verify-file", type=Path, help="Verify a single JSON file without promoting")
    ap.add_argument("--promote", type=Path, help="Verify staging JSON and promote to certificates/ on PASS")
    ap.add_argument("--verify-all", action="store_true", help="Verify all promoted certificates and SHA256SUMS.txt")
    ap.add_argument("--allow-tie", action="store_true", help="Allow baseline ties (for calibration sanity checks)")
    args = ap.parse_args()

    if args.verify_file:
        ok, msg = verify_certificate_file(args.verify_file, allow_baseline_tie=args.allow_tie)
        print(msg)
        return 0 if ok else 1

    if args.promote:
        src = args.promote.resolve()
        if not src.exists():
            print(f"FAIL: staging file not found: {src}", file=sys.stderr)
            return 1
        ok, msg = verify_certificate_file(src, allow_baseline_tie=args.allow_tie)
        print(msg)
        if not ok:
            return 1
        dst = CERT_DIR / src.name
        shutil.copy2(src, dst)
        update_sha_manifest()
        print(f"PROMOTED: {src.name} -> certificates/ and locked in SHA256SUMS.txt")
        return 0

    if args.verify_all:
        return verify_all_promoted()

    ap.print_help()
    return 0


if __name__ == "__main__":
    sys.exit(main())

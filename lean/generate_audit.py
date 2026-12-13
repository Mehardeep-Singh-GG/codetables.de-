#!/usr/bin/env python3
"""Certificate-to-Lean generator (`lean/generate_audit.py`).

Generates modular Lean 4 kernel-verified files under `lean/QecCert/QecCert/Audit/`:
  - `HuberGrasslQ5.lean` : exact Huber-Grassl q = 5 QMDS quantum-LP Farkas refutations
  - `Stabilizer.lean`     : all promoted (or benchmark) stabilizer codes
  - `CWS.lean`            : all promoted (or benchmark) CWS non-additive codes
  - `Farkas.lean`         : all promoted Farkas LP / split-LP / MILP-tree certificates
  - `SDP.lean`            : all promoted rational LDL^T Terwilliger SDP certificates
  - Root `Audit.lean` importing all active sub-modules.

Every generated theorem uses `decide +kernel` over `QecCert/Reflection/*` (no `native_decide`,
no `sorry`, no custom axioms), and builds cleanly via `/Users/mac/.elan/bin/lake build --wfail`.
"""
import argparse
import json
import math
import re
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
LEAN_PKG = HERE / "QecCert"
AUDIT_DIR = LEAN_PKG / "QecCert" / "Audit"
CERT_DIR = ROOT / "certificates"
BENCH_DIR = ROOT / "compute" / "benchmarks"

sys.path.insert(0, str(HERE / "scripts"))
sys.path.insert(0, str(CERT_DIR))
import qmds_farkas  # noqa: E402
import verify_all   # noqa: E402


# ---------------------------------------------------------------------------
# Lean literal and Braun tree helpers
# ---------------------------------------------------------------------------

def braun(xs: List[Any], leaf) -> str:
    if not xs:
        return ".empty"
    return f"(.node {leaf(xs[0])} {braun(xs[1::2], leaf)} {braun(xs[2::2], leaf)})"


def int_lit(x: int) -> str:
    x = int(x)
    return f"({x})" if x < 0 else str(x)


def nat_lit(x: int) -> str:
    x = int(x)
    assert x >= 0
    return str(x)


def rowkind_lit(rk: str) -> str:
    assert rk in ("eq", "ge")
    return f".{rk}"


def fp_lit(p: int, x: int) -> str:
    return f"({int(x) % p} : Fp {p})"


def f4_lit(c0: int, c1: int) -> str:
    return f"(⟨{int(c0) % 2}, {int(c1) % 2}⟩ : F4)"


def f8_lit(c0: int, c1: int, c2: int) -> str:
    return f"(⟨{int(c0) % 2}, {int(c1) % 2}, {int(c2) % 2}⟩ : F8)"


def fuel_for(m: int) -> int:
    f = 0
    while (1 << f) < max(1, m):
        f += 1
    return f


def sanitize_ident(s: str) -> str:
    s = re.sub(r"[^A-Za-z0-9_]", "_", s)
    if s and s[0].isdigit():
        s = "c_" + s
    return s


# ---------------------------------------------------------------------------
# Finite-field linear algebra helpers over F_p (p in {2, 3, 5, 7})
# ---------------------------------------------------------------------------

def gf_mat_inv_fp(M: List[List[int]], p: int) -> List[List[int]]:
    """Exact inverse of an r x r matrix over F_p."""
    r = len(M)
    aug = [[x % p for x in M[i]] + [1 if i == j else 0 for j in range(r)] for i in range(r)]
    for col in range(r):
        piv = next((i for i in range(col, r) if aug[i][col] != 0), None)
        if piv is None:
            raise ValueError("Pivot submatrix is singular!")
        aug[col], aug[piv] = aug[piv], aug[col]
        inv = pow(aug[col][col], p - 2, p)
        aug[col] = [(x * inv) % p for x in aug[col]]
        for i in range(r):
            if i != col and aug[i][col] != 0:
                f = aug[i][col]
                aug[i] = [(a - f * b) % p for a, b in zip(aug[i], aug[col])]
    return [row[r:] for row in aug]


def gf_rref_pcols_fp(M: List[List[int]], p: int) -> Tuple[List[List[int]], List[int]]:
    return verify_all.rref_fp(M, p)


def poly_is_default_basis(p: int, m: int, f_poly: List[int]) -> None:
    """Verify field polynomial matches QecCert's F4 or F8 instance if m > 1."""
    if m == 1:
        return
    f_poly = verify_all.poly_trim(f_poly, p)
    if (p, m) == (2, 2):
        assert f_poly == [1, 1, 1], f"Unsupported F_4 poly {f_poly}; expected [1,1,1] (w^2+w+1)"
    elif (p, m) == (2, 3):
        assert f_poly == [1, 1, 0, 1], f"Unsupported F_8 poly {f_poly}; expected [1,1,0,1] (g^3+g+1)"
    else:
        raise ValueError(f"Unsupported extension F_{{{p}^{m}}} in Lean kernel audit")


def symp_vec_from_interleaved(row_int: List[int], p: int, m: int, n: int) -> Tuple[List[Any], List[Any]]:
    """Extract (x_elems, z_elems) of length n from interleaved width 2*n*m vector."""
    assert len(row_int) == 2 * n * m
    xs, zs = [], []
    for q_idx in range(n):
        base = q_idx * 2 * m
        xc = [row_int[base + a] % p for a in range(m)]
        zc = [row_int[base + m + a] % p for a in range(m)]
        if m == 1:
            xs.append(xc[0])
            zs.append(zc[0])
        elif (p, m) == (2, 2):
            xs.append((xc[0], xc[1]))
            zs.append((zc[0], zc[1]))
        elif (p, m) == (2, 3):
            xs.append((xc[0], xc[1], xc[2]))
            zs.append((zc[0], zc[1], zc[2]))
    return xs, zs


def field_types(p: int, m: int) -> Tuple[str, str, Any, str, str]:
    """Return (K_ty, F_ty, F_lit_fn, elems_name, mem_elems_name)."""
    K_ty = f"(Fp {p})"
    if m == 1:
        return K_ty, K_ty, (lambda x: fp_lit(p, x)), f"elemsFp{p}", f"mem_elemsFp{p}"
    if (p, m) == (2, 2):
        return K_ty, "F4", (lambda x: f4_lit(x[0], x[1])), "elemsF4", "mem_elemsF4"
    if (p, m) == (2, 3):
        return K_ty, "F8", (lambda x: f8_lit(x[0], x[1], x[2])), "elemsF8", "mem_elemsF8"
    raise ValueError(f"Unsupported q={p}^{m}")


# ---------------------------------------------------------------------------
# 1. Huber–Grassl q = 5 QMDS Quantum-LP Farkas module
# ---------------------------------------------------------------------------

def qlp_farkas_lean(tag: str, q: int, n: int, k: int, d: int, pure: bool,
                    support: List[Tuple[int, int]], rows: List[List[int]], chunk: int = 6) -> Tuple[str, str]:
    S = len(support)
    rIdx = [r for r, _ in support]
    w = [int(x) for _, x in support]
    tab = [rows[r] for r in rIdx]
    fuelS = fuel_for(S)
    fuelN = fuel_for(n + 1)
    pure_lit = "true" if pure else "false"
    out = []
    out.append(f"/-! ### `[[{n},{k},{d}]]_{q}` (pure = {pure_lit}): {S}-row integer Farkas certificate -/\n")
    out.append(f"def {tag}_rT : Braun Nat :=\n  {braun(rIdx, nat_lit)}\n")
    out.append(f"def {tag}_wT : Braun Int :=\n  {braun(w, int_lit)}\n")
    out.append(f"def {tag}_tab : Braun (Braun Int) :=\n  {braun(tab, lambda row: braun(row, int_lit))}\n")
    out.append(f"theorem {tag}_core :\n    checkFarkasCore {3 * n + 2} {n} {S} (qlpKind {n} {k} {d}) {tag}_rT {tag}_wT {tag}_tab {fuelS} {fuelN} = true := by\n  decide +kernel\n")
    chunks = []
    lo = 0
    while lo < S:
        ln = min(chunk, S - lo)
        cname = f"{tag}_tab_{lo}"
        out.append(f"theorem {cname} :\n    checkTableRows (qlpEntryWith binomFast {q} {n} {k} {d} {pure_lit}) {n} {tag}_rT {tag}_tab {fuelN} {fuel_for(ln)} {lo} {ln} = true := by\n  decide +kernel\n")
        chunks.append((lo, ln, cname))
        lo += ln
    expr = f"(of_checkTableRows _ _ _ _ _ _ _ _ {chunks[0][2]})"
    for (_, _, cname) in chunks[1:]:
        expr = f"(range_glue (Q := fun s => ∀ c, c < {n} + 1 → tabAt {tag}_tab s c = qlpEntryWith binomFast {q} {n} {k} {d} {pure_lit} ({tag}_rT.getD 0 s) c) {expr} (of_checkTableRows _ _ _ _ _ _ _ _ {cname}))"
    out.append(f"theorem {tag}_htab : ∀ s, 0 ≤ s → s < 0 + {S} → ∀ c, c < {n} + 1 →\n    tabAt {tag}_tab s c = qlpEntryWith binomFast {q} {n} {k} {d} {pure_lit} ({tag}_rT.getD 0 s) c :=\n  {expr}\n")
    thm = f"qlp_q{q}_n{n}_k{k}_d{d}_infeasible"
    out.append(f"/-- **Kernel-checked:** no `[[{n},{k},d']]_{q}` code (`d' ≥ {d}`, pure = {pure_lit}) passes the quantum LP. -/\n"
               f"theorem {thm} :\n    ¬ ∃ A : Fin ({n} + 1) → ℚ, QuantumLPFeasible {q} {n} {k} {d} {pure_lit} A :=\n"
               f"  quantumLP_infeasible_of_checks {q} {n} {k} {d} {S} {pure_lit} {tag}_rT {tag}_wT {tag}_tab {fuelS} {fuelN}\n"
               f"    (by decide) {tag}_core {tag}_htab\n")
    out.append(f"theorem {thm}_all :\n    ∀ d', {d} ≤ d' → ¬ ∃ A : Fin ({n} + 1) → ℚ, QuantumLPFeasible {q} {n} {k} d' {pure_lit} A :=\n"
               f"  fun _ hd ⟨A, hA⟩ => {thm} ⟨A, quantumLP_mono hd hA⟩\n")
    return "\n".join(out), f"{thm}_all"


def gen_hg_q5(only_n: Optional[List[int]] = None) -> Tuple[str, List[str]]:
    targets = [(5, 27, 1, 14), (5, 28, 0, 15), (5, 31, 1, 16),
               (5, 32, 0, 17), (5, 35, 1, 18), (5, 36, 0, 19)]
    if only_n is not None:
        targets = [t for t in targets if t[1] in only_n]
    parts, thms = [], []
    for (q, n, k, d) in targets:
        for pure in (False, True):
            if k == 0 and not pure:
                continue
            rows, kinds = qmds_farkas.build_rows(q, n, k, d, pure)
            u, _ = qmds_farkas.exact_phase1_farkas(rows, kinds)
            if u is None:
                continue
            w = qmds_farkas.to_integer_multipliers(u)
            ok, _ = qmds_farkas.check_farkas(rows, kinds, [Fraction(x) for x in w])
            assert ok
            txt, thm = qlp_farkas_lean(f"hg_q{q}_n{n}", q, n, k, d, pure,
                                       [(r, w[r]) for r in range(len(w)) if w[r] != 0], rows)
            parts.append(txt)
            thms.append(thm)
            print(f"  [HuberGrasslQ5] {thm} (pure={pure}, {sum(1 for x in w if x)} mults)", file=sys.stderr)
            break
    header = ("import QecCert.Reflection.Farkas\n\n"
              "/-!\n# Kernel audit: Huber–Grassl `q = 5` QMDS quantum-LP refutations\n\n"
              "Generated by `lean/generate_audit.py` — do not edit by hand.\n-/\n\n"
              "namespace QecCert.Audit\n\nopen QecCert\n\n")
    return header + "\n".join(parts) + "\nend QecCert.Audit\n", thms


# ---------------------------------------------------------------------------
# 2. Stabilizer certificates (`Stabilizer.lean`)
# ---------------------------------------------------------------------------

def stabilizer_lean_block(tag: str, cert: Dict[str, Any], exhaustive_dist: bool = False) -> Tuple[str, List[str]]:
    params = cert["parameters"]
    q, p, m = int(params["q"]), int(params["p"]), int(params["m"])
    n, k, d = int(params["n"]), int(params["k"]), int(params["d_claimed"])
    is_pure = bool(params["is_pure"])
    poly_is_default_basis(p, m, cert["field_spec"]["poly"])
    K_ty, F_ty, F_lit, elems_nm, mem_nm = field_types(p, m)

    H_int, wit_int = verify_all.decode_stabilizer_matrix(cert, p, m, n, k)
    assert wit_int is not None, f"{tag}: missing witness_logical"
    r = m * (n - k)
    cols = 2 * n * m
    fuelR, fuelN, fuelCols = fuel_for(r), fuel_for(n), fuel_for(cols)

    _, pcols = gf_rref_pcols_fp(H_int, p)
    assert len(pcols) == r, f"{tag}: rank mismatch {len(pcols)} != {r}"
    P_sub = [[H_int[i][pc] for pc in pcols] for i in range(r)]
    P_inv = gf_mat_inv_fp(P_sub, p)

    out = []
    out.append(f"/-! ### Stabilizer code `[[{n},{k},{d}]]_{q}` (`{tag}`, pure={is_pure}) -/\n")
    row_defs = []
    for idx, row in enumerate(H_int):
        xs, zs = symp_vec_from_interleaved(row, p, m, n)
        out.append(f"def {tag}_H_{idx} : SympVec {F_ty} {n} :=\n"
                   f"  sympVecOfBraun {n}\n"
                   f"    {braun(xs, F_lit)}\n"
                   f"    {braun(zs, F_lit)}")
        row_defs.append(f"{tag}_H_{idx}")
    # Balanced Braun lookup for H so row access is O(log r) in the kernel too!
    out.append(f"def {tag}_H_braun : Braun (SympVec {F_ty} {n}) :=\n  {braun(row_defs, lambda s: s)}\n")
    out.append(f"def {tag}_H : Fin {r} → SympVec {F_ty} {n} := fun i =>\n  {tag}_H_braun.getD 0 i.val\n")
    out.append(f"def {tag}_piv_braun : Braun (Fin {cols}) :=\n  {braun(pcols, lambda pc: f'⟨{pc}, by decide⟩')}\n")
    out.append(f"def {tag}_pivots : Fin {r} → Fin (2 * TraceField.deg {K_ty} {F_ty} * {n}) := fun b =>\n  {tag}_piv_braun.getD ⟨0, by decide⟩ b.val\n")
    out.append(f"def {tag}_pinv_braun : Braun (Braun ({K_ty})) :=\n  {braun(P_inv, lambda row: braun(row, lambda x: fp_lit(p, x)))}\n")
    out.append(f"def {tag}_Pinv : Fin {r} → Fin {r} → {K_ty} := fun b j =>\n  ({tag}_pinv_braun.getD .empty b.val).getD 0 j.val\n")

    # Chunked pivot-inverse and isotropy checks (so even r=36, n=76 finishes cleanly in sub-second chunks!)
    piv_chunk = 4
    piv_chunks = []
    for lo in range(0, r, piv_chunk):
        ln = min(piv_chunk, r - lo)
        cn = f"{tag}_piv_{lo}"
        out.append(f"theorem {cn} : checkPivotInvRows {K_ty} {tag}_H {tag}_pivots {tag}_Pinv {fuelR} {lo} {ln} = true := by decide +kernel")
        piv_chunks.append(cn)
    piv_expr = f"(of_checkPivotInvRows {tag}_H {tag}_pivots {tag}_Pinv {fuelR} 0 {min(piv_chunk, r)} (by decide) {piv_chunks[0]})"
    for lo_idx, cn in enumerate(piv_chunks[1:], start=1):
        lo = lo_idx * piv_chunk
        ln = min(piv_chunk, r - lo)
        piv_expr = f"(range_glue {piv_expr} (of_checkPivotInvRows {tag}_H {tag}_pivots {tag}_Pinv {fuelR} {lo} {ln} (by decide) {cn}))"
    out.append(f"theorem {tag}_hpiv : ∀ i, 0 ≤ i → i < 0 + {r} → ∀ (hi : i < {r}) (j : Fin {r}),\n"
               f"    finSum (fun b : Fin {r} => sympToCoords {K_ty} ({tag}_H ⟨i, hi⟩) ({tag}_pivots b) * {tag}_Pinv b j) =\n"
               f"    if (⟨i, hi⟩ : Fin {r}) = j then 1 else 0 :=\n  {piv_expr}\n")

    iso_chunk = 4
    iso_chunks = []
    for lo in range(0, r, iso_chunk):
        ln = min(iso_chunk, r - lo)
        cn = f"{tag}_iso_{lo}"
        out.append(f"theorem {cn} : checkIsoUpperRows {K_ty} {tag}_H {fuelR} {fuelN} {lo} {ln} = true := by decide +kernel")
        iso_chunks.append(cn)
    iso_expr = f"(of_checkIsoUpperRows {tag}_H {fuelR} {fuelN} 0 {min(iso_chunk, r)} (by decide) {iso_chunks[0]})"
    for lo_idx, cn in enumerate(iso_chunks[1:], start=1):
        lo = lo_idx * iso_chunk
        ln = min(iso_chunk, r - lo)
        iso_expr = f"(range_glue {iso_expr} (of_checkIsoUpperRows {tag}_H {fuelR} {fuelN} {lo} {ln} (by decide) {cn}))"
    out.append(f"theorem {tag}_hiso : ∀ a, 0 ≤ a → a < 0 + {r} → ∀ (ha : a < {r}) (b : Fin {r}), a < b.val →\n"
               f"    traceSympForm (K := {K_ty}) ({tag}_H ⟨a, ha⟩) ({tag}_H b) = 0 :=\n  {iso_expr}\n")

    thms = []
    if k >= 1:
        wxs, wzs = symp_vec_from_interleaved(wit_int, p, m, n)
        out.append(f"def {tag}_w : SympVec {F_ty} {n} :=\n"
                   f"  sympVecOfBraun {n}\n    {braun(wxs, F_lit)}\n    {braun(wzs, F_lit)}")
        # Find exact colDiff in Python matching Symplectic.sympToCoords ordering: q*(2*m) + (0/m + a)
        # Note: wit_int is ALREADY interleaved q*(2*m) + a (x) and q*(2*m) + m + a (z)!
        H_rref, _ = gf_rref_pcols_fp(H_int, p)
        # Compute c* = w_piv * P_inv and w_proj = sum c*_j H_j
        w_piv = [wit_int[pc] for pc in pcols]
        c_star = [sum(w_piv[b] * P_inv[b][j] for b in range(r)) % p for j in range(r)]
        w_proj = [sum(c_star[j] * H_int[j][c] for j in range(r)) % p for c in range(cols)]
        col_diff = next((c for c in range(cols) if wit_int[c] != w_proj[c]), None)
        assert col_diff is not None, f"{tag}: witness lies inside rowSpan!"
        out.append(f"theorem {tag}_wit_ok : checkStabLogicalWitness {K_ty} {tag}_H {tag}_pivots {tag}_Pinv {tag}_w ⟨{col_diff}, by decide⟩ {d} {fuelR} {fuelN} = true := by decide +kernel\n")
        thm_gen = f"stab_{tag}_gen_and_witness"
        out.append(f"theorem {thm_gen} :\n"
                   f"    IsStabilizerGen {K_ty} {tag}_H ∧ stabDual {K_ty} {tag}_H {tag}_w ∧ ¬ stabSubspace {K_ty} {tag}_H {tag}_w ∧ sympWeight {tag}_w = {d} :=\n"
                   f"  stabilizer_witness_of_checks {tag}_H {tag}_pivots {tag}_Pinv {tag}_w ⟨{col_diff}, by decide⟩ {d} {fuelR} {fuelN}\n"
                   f"    (by decide) (by decide) {tag}_hpiv {tag}_hiso {tag}_wit_ok\n")
        thms.append(thm_gen)
    else:
        # k = 0 self-dual: witness must lie in C \ {0}, so recover c_wit from pivot columns!
        w_piv = [wit_int[pc] for pc in pcols]
        c_wit = [sum(w_piv[b] * P_inv[b][j] for b in range(r)) % p for j in range(r)]
        w_rec = [sum(c_wit[j] * H_int[j][c] for j in range(r)) % p for c in range(cols)]
        assert w_rec == wit_int, f"{tag}: k=0 witness not in rowSpan(H)!"
        out.append(f"def {tag}_cwit_braun : Braun ({K_ty}) :=\n  {braun(c_wit, lambda x: fp_lit(p, x))}")
        out.append(f"def {tag}_cwit : Fin {r} → {K_ty} := fun i => {tag}_cwit_braun.getD 0 i.val")
        out.append(f"theorem {tag}_wit_ok : checkSelfDualWitness {K_ty} {tag}_H {tag}_cwit {d} {fuelR} {fuelN} = true := by decide +kernel\n")
        thm_gen = f"stab_{tag}_gen_and_witness"
        out.append(f"theorem {thm_gen} :\n"
                   f"    IsStabilizerGen {K_ty} {tag}_H ∧ stabDual {K_ty} {tag}_H (linCombSymp {tag}_cwit {tag}_H) ∧\n"
                   f"    linCombSymp {tag}_cwit {tag}_H ≠ 0 ∧ sympWeight (linCombSymp {tag}_cwit {tag}_H) = {d} :=\n"
                   f"  selfDual_witness_of_checks {tag}_H {tag}_pivots {tag}_Pinv {tag}_cwit {d} {fuelR} {fuelN}\n"
                   f"    (by decide) (by decide) {tag}_hpiv {tag}_hiso {tag}_wit_ok\n")
        thms.append(thm_gen)

    # Optional small-n exhaustive exact distance check (only when kernel count is small: <= 5000 work units)
    est_paulis = sum(math.comb(n, w) * ((q * q - 1) ** w) for w in range(d))
    est_work = est_paulis * r * n
    if exhaustive_dist and est_work <= 5000:
        pure_mode = "true" if (is_pure or k == 0) else "false"
        out.append(f"theorem {tag}_dist_ok : enumStabBelow {K_ty} {elems_nm} {tag}_H {tag}_pivots {tag}_Pinv {pure_mode} {fuelR} {fuelN} {fuelCols} {n} {d - 1} (fun _ => 0) (fun _ => 0) = true := by decide +kernel\n")
        if is_pure or k == 0:
            thm_ex = f"stab_{tag}_exact_pure"
            out.append(f"theorem {thm_ex} :\n"
                       f"    IsPureStabilizerCode {K_ty} {F_ty} {n} {k} {d} {tag}_H ∧ IsExactStabilizerCode {K_ty} {F_ty} {n} {k} {d} {tag}_H := by\n"
                       f"  have hpure : IsPureStabilizerCode {K_ty} {F_ty} {n} {k} {d} {tag}_H :=\n"
                       f"    stabilizer_pure_of_checks (K := {K_ty}) (F := {F_ty}) (n := {n}) (k := {k}) (d := {d}) {elems_nm} {mem_nm} {tag}_H {tag}_pivots {tag}_Pinv\n"
                       f"      (by decide) {fuelR} {fuelN} {fuelCols} (by decide) (by decide) {thm_gen}.1 (Or.inr {tag}_dist_ok)\n"
                       f"  refine ⟨hpure, pure_implies_stabilizerCode hpure, ?_⟩\n"
                       + (f"  exact ⟨linCombSymp {tag}_cwit {tag}_H, by simp [IsNontrivialLogical]; exact ⟨{thm_gen}.2.1, {thm_gen}.2.2.1⟩, {thm_gen}.2.2.2⟩\n"
                          if k == 0 else
                          f"  exact ⟨{tag}_w, by simp [IsNontrivialLogical]; exact ⟨{thm_gen}.2.1, {thm_gen}.2.2.1⟩, {thm_gen}.2.2.2⟩\n"))
            thms.append(thm_ex)
        else:
            thm_ex = f"stab_{tag}_exact"
            out.append(f"theorem {thm_ex} :\n    IsExactStabilizerCode {K_ty} {F_ty} {n} {k} {d} {tag}_H := by\n"
                       f"  have hcode : IsStabilizerCode {K_ty} {F_ty} {n} {k} {d} {tag}_H :=\n"
                       f"    stabilizer_code_of_checks (K := {K_ty}) (F := {F_ty}) (n := {n}) (k := {k}) (d := {d}) {elems_nm} {mem_nm} {tag}_H {tag}_pivots {tag}_Pinv\n"
                       f"      (by decide) (by decide) {fuelR} {fuelN} {fuelCols} (by decide) (by decide) {thm_gen}.1 (Or.inr {tag}_dist_ok)\n"
                       f"  exact ⟨hcode, {tag}_w, by simp [IsNontrivialLogical]; exact ⟨{thm_gen}.2.1, {thm_gen}.2.2.1⟩, {thm_gen}.2.2.2⟩\n")
            thms.append(thm_ex)
    return "\n".join(out), thms


# ---------------------------------------------------------------------------
# 3. Non-Additive CWS certificates (`CWS.lean`)
# ---------------------------------------------------------------------------

def cws_lean_block(tag: str, cert: Dict[str, Any]) -> Tuple[str, List[str]]:
    params = cert["parameters"]
    n, K, d = int(params["n"]), int(params["K"]), int(params["d_claimed"])
    g_masks = [sum((row[j] << j) for j in range(n)) for row in cert["graph_adjacency"]]
    cw_masks = [sum((row[j] << j) for j in range(n)) for row in cert["codewords"]]
    fuelN, fuelK = fuel_for(n), fuel_for(K)
    wit = cert["knill_laflamme_audit"]["witness_error"]
    wu = sum((b << j) for j, b in enumerate(wit["u"]))
    wv = sum((b << j) for j, b in enumerate(wit["v"]))
    a_idx = int(wit.get("codeword_a", 0))
    b_idx = int(wit.get("codeword_b", 0))
    # If diagonal witness missed explicit indices, find violating (a, b) pair
    if wit.get("type") == "diagonal_parity" or (a_idx == b_idx and wu != 0):
        cl = wv
        uu = wu
        while uu:
            lsb = uu & -uu
            cl ^= g_masks[lsb.bit_length() - 1]
            uu ^= lsb
        if cl == 0:
            p0 = (cw_masks[0] & wu).bit_count() & 1
            a_idx = 0
            b_idx = next(idx for idx, cm in enumerate(cw_masks) if ((cm & wu).bit_count() & 1) != p0)

    out = [f"/-! ### CWS `(({n},{K},{d}))_2` (`{tag}`) -/\n",
           f"def {tag}_gT : Braun Nat :=\n  {braun(g_masks, nat_lit)}",
           f"def {tag}_cwT : Braun Nat :=\n  {braun(cw_masks, nat_lit)}",
           f"theorem {tag}_kl_ok : checkCWSCert {n} {K} {d} {tag}_gT {tag}_cwT {fuelN} {fuelK} = true := by decide +kernel",
           f"theorem {tag}_wit_ok : checkCWSWitness {n} {K} {d} {tag}_gT {tag}_cwT {a_idx} {b_idx} {wu} {wv} {fuelN} = true := by decide +kernel\n",
           f"theorem cws_{tag}_knill_laflamme :\n"
           f"    IsValidCWSCode {d} (graphOfMasks {n} {tag}_gT) (codewordsOfMasks {n} {K} {tag}_cwT) ∧\n"
           f"    SatisfiesKnillLaflamme {d} (fun a => cwsBasisState (graphOfMasks {n} {tag}_gT) (codewordsOfMasks {n} {K} {tag}_cwT a)) ∧\n"
           f"    ¬ IsValidCWSCode ({d} + 1) (graphOfMasks {n} {tag}_gT) (codewordsOfMasks {n} {K} {tag}_cwT) := by\n"
           f"  have h := cws_knill_laflamme_of_check {n} {K} {d} {tag}_gT {tag}_cwT {fuelN} {fuelK} {tag}_kl_ok\n"
           f"  exact ⟨h.1, h.2, cws_witness_of_check {n} {K} {d} {tag}_gT {tag}_cwT {a_idx} {b_idx} {wu} {wv} {fuelN} (by decide) h.1.1 {tag}_wit_ok⟩\n"]
    return "\n".join(out), [f"cws_{tag}_knill_laflamme"]


# ---------------------------------------------------------------------------
# 4. General Farkas LP / Split-LP / MILP-Tree (`Farkas.lean`)
# ---------------------------------------------------------------------------

def frac_num_den(x: Fraction) -> Tuple[int, int]:
    return int(x.numerator), int(x.denominator)


def sparse_farkas_rat_lean(tag: str, resolver, max_col_init: int, dual_entries: List[Dict[str, Any]],
                           chunk: int = 8) -> Tuple[str, int, str]:
    """Emit cleared-integer Farkas certificate for any `verify_all` resolver without branch cuts."""
    rows_frac: List[Tuple[str, Dict[int, Fraction], Fraction]] = []
    max_col = max_col_init
    for e in dual_entries:
        u_val = verify_all.parse_dual_val(e)
        if u_val == 0:
            continue
        rid = e["row_id"]
        res = resolver(rid)
        assert res is not None, f"{tag}: unknown rid {rid}"
        rtype, rdict = res
        assert rtype == e["row_type"]
        if rtype == "ge":
            assert u_val >= 0
        if rdict:
            max_col = max(max_col, max(rdict.keys()))
        rows_frac.append((rtype, rdict, u_val))

    assert rows_frac, f"{tag}: empty dual_u support"
    N = max_col
    S = len(rows_frac)
    row_dens = []
    M_int = []
    u_fracs = []
    kinds = []
    for rtype, rdict, u_val in rows_frac:
        L_r = 1
        for cf in rdict.values():
            L_r = math.lcm(L_r, cf.denominator)
        row_dens.append(L_r)
        M_int.append([int(rdict.get(c, Fraction(0)) * L_r) for c in range(N + 1)])
        u_fracs.append(u_val)
        kinds.append(rtype)

    L_tot = 1
    for s in range(S):
        L_tot = math.lcm(L_tot, u_fracs[s].denominator * row_dens[s])
    alpha_eff = [int(u_fracs[s] * (L_tot // row_dens[s])) for s in range(S)]

    comb = [sum(alpha_eff[s] * M_int[s][c] for s in range(S)) for c in range(N + 1)]
    assert comb[0] < 0 and all(v <= 0 for v in comb[1:]), f"{tag}: invalid Farkas comb {comb[:5]}"

    fuelS, fuelN = fuel_for(S), fuel_for(N + 1)
    rIdx = list(range(S))
    out = [f"/-! ### General Rational Farkas Certificate `{tag}` (`S = {S}`, `N = {N}`) -/\n",
           f"def {tag}_kindsT : Braun RowKind :=\n  {braun(kinds, rowkind_lit)}",
           f"def {tag}_densT : Braun Nat :=\n  {braun(row_dens, nat_lit)}",
           f"def {tag}_rT : Braun Nat :=\n  {braun(rIdx, nat_lit)}",
           f"def {tag}_alphaT : Braun Int :=\n  {braun(alpha_eff, int_lit)}",
           f"def {tag}_tab : Braun (Braun Int) :=\n  {braun(M_int, lambda row: braun(row, int_lit))}\n",
           f"theorem {tag}_core : checkFarkasCore {S} {N} {S} (fun r => {tag}_kindsT.getD .eq r) {tag}_rT {tag}_alphaT {tag}_tab {fuelS} {fuelN} = true := by decide +kernel"]

    chunks = []
    lo = 0
    while lo < S:
        ln = min(chunk, S - lo)
        cname = f"{tag}_tab_{lo}"
        out.append(f"theorem {cname} : checkTableRows (fun r c => tabAt {tag}_tab r c) {N} {tag}_rT {tag}_tab {fuelN} {fuel_for(ln)} {lo} {ln} = true := by decide +kernel")
        chunks.append((lo, ln, cname))
        lo += ln
    expr = f"(of_checkTableRows (fun r c => tabAt {tag}_tab r c) {N} {tag}_rT {tag}_tab {fuelN} {fuel_for(chunks[0][1])} {chunks[0][0]} {chunks[0][1]} {chunks[0][2]})"
    for (clo, cln, cname) in chunks[1:]:
        expr = f"(range_glue {expr} (of_checkTableRows (fun r c => tabAt {tag}_tab r c) {N} {tag}_rT {tag}_tab {fuelN} {fuel_for(cln)} {clo} {cln} {cname}))"
    out.append(f"theorem {tag}_htab : ∀ s, 0 ≤ s → s < 0 + {S} → ∀ c, c < {N} + 1 →\n"
               f"    tabAt {tag}_tab s c = tabAt {tag}_tab ({tag}_rT.getD 0 s) c :=\n  {expr}\n")

    thm = f"farkas_{tag}_infeasible"
    out.append(f"theorem {thm} :\n"
               f"    ¬ ∃ A : Fin ({N} + 1) → ℚ,\n"
               f"      RatFarkasFeasible {S} {N} (fun r => {tag}_kindsT.getD .eq r) (fun r c => tabAt {tag}_tab r c)\n"
               f"        (braunDen {tag}_densT) (braunDen_pos {tag}_densT) A :=\n"
               f"  farkas_rat_of_checks (fun r => {tag}_kindsT.getD .eq r) (fun r c => tabAt {tag}_tab r c)\n"
               f"    (braunDen {tag}_densT) (braunDen_pos {tag}_densT) {tag}_rT {tag}_alphaT {tag}_tab {L_tot} (by decide +kernel) {fuelS} {fuelN} (by decide) {tag}_core {tag}_htab\n")
    return "\n".join(out), N, thm


def _build_rxry_branch_context(prob: Dict[str, Any]):
    """Construct independent rxry_split_lp branch constants and resolver builder matching `verify_all`."""
    q = int(prob["q"])
    assert q == 2, "rxry_split_lp only applies to q=2"
    n, k, d, u = int(prob["n"]), int(prob["k"]), int(prob["d"]), int(prob["u"])
    t = n - u
    fixed_A = prob.get("fixed_A")
    code_type = prob.get("code_type", "general")
    explicit_gc = prob.get("global_case")
    force_ge1_w = prob.get("force_a_ge1_weight")

    ok_z, z_info = verify_all._infer_verified_zero_A(prob, allow_sub_cuts=(force_ge1_w is None))
    assert ok_z, f"rxry zero_A check failed: {z_info}"
    zero_vars, is_pure = z_info
    gc_consts, required_branches = verify_all._rxry_required_branches(n, k, u, fixed_A, code_type, explicit_gc)
    T_buckets, U_buckets, MT, MU = verify_all._rxry_twist_matrices(t, u)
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
    t_fac, u_fac = math.factorial(t), math.factorial(u)
    t_mult = [(t_fac // (math.factorial(bT[0]) * math.factorial(bT[1]) * math.factorial(bT[2]))) * (1 << bT[2]) for bT in T_buckets]
    u_mult = [(u_fac // (math.factorial(bU[0]) * math.factorial(bU[1]) * math.factorial(bU[2]))) * (1 << bU[2]) for bU in U_buckets]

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
    id_bidx = key_to_bidx[f"{t}_0_0__{u}_0_0"]
    xu_bidx = key_to_bidx[f"{t}_0_0__0_0_{u}"]
    yb_bidx = key_to_bidx[f"{t}_0_0__0_{u}_0"]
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

    def make_branch_resolver(gc: int, qc: int, ym: str):
        sigma0, tau0 = gc_consts[gc]
        TB = verify_all._q2_binary_case_constants(n, k, qc)[1]

        def resolve_base_row(rid: str) -> Optional[Tuple[str, Dict[int, Fraction]]]:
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
                r = [Fraction(verify_all.krawtchouk(4, n, j, i), q_nk) for i in range(n + 1)]
                r[j] -= 1
                return ("eq" if j < d else "ge", pack_global_A_row(r))
            if rid.startswith("g_shadow_") and fixed_A is None:
                j = int(rid[9:])
                if not (0 <= j <= n):
                    return None
                r = [Fraction(((-1) ** i) * verify_all.krawtchouk(4, n, j, i), q_nk) for i in range(n + 1)]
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
                parts = rid[11:].split("__", 2)
                if len(parts) != 3:
                    return None
                tauT, tauU, b_key = parts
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
                kind_c, sep, b_key = rid[13:14], rid[14:15], rid[15:]
                if sep != "_" or b_key not in key_to_bidx:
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
                kind_o, sep, b_key = rid[12:13], rid[13:14], rid[14:]
                if sep != "_" or b_key not in key_to_bidx:
                    return None
                idx = key_to_bidx[b_key]
                phi_idx = b_phi_y[idx]
                if not (idx < phi_idx):
                    return None
                if kind_o == "A" and ym == "normalizer_stabilizer":
                    return ("eq", {1 + idx: Fraction(1), 1 + phi_idx: Fraction(-1)})
                if kind_o in ("B", "S") and ym in ("normalizer_logical", "normalizer_stabilizer"):
                    tt = "000" if kind_o == "B" else "111"
                    r1, r2 = raw_tw_row(tt, tt, idx), raw_tw_row(tt, tt, phi_idx)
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
                    m_O, m_C = (Fraction(1), Fraction(-(1 << exp_pow))) if exp_pow >= 0 else (Fraction(1 << (-exp_pow)), Fraction(-1))
                    d_row = {}
                    for idx in o_idxs:
                        d_row[1 + idx] = d_row.get(1 + idx, Fraction(0)) + m_O
                    for idx in c_idxs:
                        d_row[1 + idx] = d_row.get(1 + idx, Fraction(0)) + m_C
                    return ("eq", {col: val for col, val in d_row.items() if val != 0})
                d_row = {}
                for idx in o_idxs:
                    for col, val in raw_tw_row("000", "000", idx).items():
                        d_row[col] = d_row.get(col, Fraction(0)) + val
                    d_row[1 + idx] = d_row.get(1 + idx, Fraction(0)) - Fraction(q_nk * (1 << (2 * k)))
                return ("eq", {col: val for col, val in d_row.items() if val != 0})
            return None

        return resolve_base_row

    def resolve_var_col(var_id: str) -> int:
        if var_id in key_to_bidx:
            return 1 + key_to_bidx[var_id]
        if var_id.startswith("A_") and fixed_A is None and int(var_id[2:]) in a_col:
            return a_col[int(var_id[2:])]
        raise ValueError(f"Unknown MILP cut var_id '{var_id}'")

    N_tot = n_b + len(active_A)
    return gc_consts, required_branches, N_tot, make_branch_resolver, resolve_var_col


def rxry_split_lp_lean_block(tag: str, cert: Dict[str, Any], chunk: int = 8) -> Tuple[str, List[str]]:
    prob = cert["problem"]
    gc_consts, required_branches, N, make_resolver, resolve_var_col = _build_rxry_branch_context(prob)
    fuelN = fuel_for(N + 1)
    out = [f"/-! ### `rxry_split_lp` Certificate `{tag}` (`N = {N}`) -/\n"]
    br_thms: List[str] = []

    def cut_list_lean(cuts: List[Tuple[int, bool, int]]) -> str:
        # Lean prepends each split onto head (`:: cuts`), so cuts[0] is deepest cut!
        elems = [f"(⟨{vcol}, by decide⟩, {'true' if is_le else 'false'}, {int_lit(rhs)})"
                 for (vcol, is_le, rhs) in reversed(cuts)]
        return "[" + ", ".join(elems) + "]"

    for ob in cert["outer_branches"]:
        gc = int(ob.get("global_case", next(iter(gc_consts.keys())) if len(gc_consts) == 1 else -1))
        qc = int(ob["qy_case"])
        ym = ob["yu_mode"]
        btag = f"{tag}_gc{gc}_qy{qc}_{sanitize_ident(ym)}"
        resolver = make_resolver(gc, qc, ym)

        # Collect all base row_ids referenced in this branch tree
        base_rids: List[str] = []
        base_rid_to_idx: Dict[str, int] = {}

        def collect_tree(node: Dict[str, Any]) -> None:
            if node["type"] == "leaf":
                for e in node["dual_u"]:
                    if verify_all.parse_dual_val(e) == 0:
                        continue
                    rid = e["row_id"]
                    if rid.startswith("cut_"):
                        continue
                    if rid not in base_rid_to_idx:
                        base_rid_to_idx[rid] = len(base_rids)
                        base_rids.append(rid)
            else:
                collect_tree(node["le_branch"])
                collect_tree(node["gt_branch"])

        collect_tree(ob["branch_tree"])
        R_base = len(base_rids)
        base_kinds, base_dens, base_M = [], [], []
        for rid in base_rids:
            res = resolver(rid)
            assert res is not None, f"{btag}: unknown base rid {rid}"
            rtype, rdict = res
            L_r = 1
            for cf in rdict.values():
                L_r = math.lcm(L_r, cf.denominator)
            base_kinds.append(rtype)
            base_dens.append(L_r)
            base_M.append([int(rdict.get(c, Fraction(0)) * L_r) for c in range(N + 1)])

        out.append(f"def {btag}_baseKinds : Braun RowKind := {braun(base_kinds, rowkind_lit)}")
        out.append(f"def {btag}_baseDens : Braun Nat := {braun(base_dens, nat_lit)}")
        out.append(f"def {btag}_baseM : Braun (Braun Int) := {braun(base_M, lambda row: braun(row, int_lit))}\n")

        leaf_ctr = [0]

        def emit_node(node: Dict[str, Any], path_cuts: List[Tuple[str, str, int]],
                      cuts_col: List[Tuple[int, bool, int]], ntag: str) -> str:
            if node["type"] == "leaf":
                lidx = leaf_ctr[0]
                leaf_ctr[0] += 1
                ltag = f"{btag}_L{lidx}"
                cut_map: Dict[str, int] = {}
                for idx_c, (vid, op, rhs) in enumerate(path_cuts):
                    # Because Lean's `SatisfiesCuts` prepends splits, path_cuts[idx_c] sits at index `(len - 1) - idx_c`
                    lean_pos = (len(cuts_col) - 1) - idx_c
                    cut_map[f"cut_{idx_c}"] = R_base + lean_pos
                    cut_map[f"cut_{vid}_{op}_{rhs}"] = R_base + lean_pos

                rIdx, M_rows, row_dens, u_fracs = [], [], [], []
                for e in node["dual_u"]:
                    u_val = verify_all.parse_dual_val(e)
                    if u_val == 0:
                        continue
                    rid = e["row_id"]
                    if rid in cut_map:
                        r_pos = cut_map[rid]
                        lean_pos = r_pos - R_base
                        idx_c = (len(cuts_col) - 1) - lean_pos
                        vid, op, rhs = path_cuts[idx_c]
                        vcol = resolve_var_col(vid)
                        row_dict = {0: Fraction(rhs), vcol: Fraction(-1)} if op == "<=" else {0: Fraction(-rhs), vcol: Fraction(1)}
                        L_r = 1
                    else:
                        r_pos = base_rid_to_idx[rid]
                        L_r = base_dens[r_pos]
                        _, rdict = resolver(rid)
                        row_dict = rdict
                    assert e["row_type"] == ("ge" if rid in cut_map else base_kinds[r_pos])
                    if e["row_type"] == "ge":
                        assert u_val >= 0
                    rIdx.append(r_pos)
                    row_dens.append(L_r)
                    M_rows.append([int(row_dict.get(c, Fraction(0)) * L_r) for c in range(N + 1)])
                    u_fracs.append(u_val)

                S = len(rIdx)
                L_tot = 1
                for s in range(S):
                    L_tot = math.lcm(L_tot, u_fracs[s].denominator * row_dens[s])
                alpha_eff = [int(u_fracs[s] * (L_tot // row_dens[s])) for s in range(S)]
                comb = [sum(alpha_eff[s] * M_rows[s][c] for s in range(S)) for c in range(N + 1)]
                assert comb[0] < 0 and all(v <= 0 for v in comb[1:])
                fuelS = fuel_for(S)
                cuts_expr = cut_list_lean(cuts_col)
                R_tot = R_base + len(cuts_col)

                out.append(f"def {ltag}_rT : Braun Nat := {braun(rIdx, nat_lit)}")
                out.append(f"def {ltag}_aT : Braun Int := {braun(alpha_eff, int_lit)}")
                out.append(f"def {ltag}_tab : Braun (Braun Int) := {braun(M_rows, lambda r: braun(r, int_lit))}")
                out.append(f"theorem {ltag}_core : checkFarkasCore {R_tot} {N} {S} (milpKind {R_base} {btag}_baseKinds) {ltag}_rT {ltag}_aT {ltag}_tab {fuelS} {fuelN} = true := by decide +kernel")
                chunks = []
                lo = 0
                while lo < S:
                    ln = min(chunk, S - lo)
                    cname = f"{ltag}_tab_{lo}"
                    out.append(f"theorem {cname} : checkTableRows (milpM {R_base} {N} {btag}_baseM {cuts_expr}) {N} {ltag}_rT {ltag}_tab {fuelN} {fuel_for(ln)} {lo} {ln} = true := by decide +kernel")
                    chunks.append((lo, ln, cname))
                    lo += ln
                expr = f"(of_checkTableRows (milpM {R_base} {N} {btag}_baseM {cuts_expr}) {N} {ltag}_rT {ltag}_tab {fuelN} {fuel_for(chunks[0][1])} {chunks[0][0]} {chunks[0][1]} {chunks[0][2]})"
                for (clo, cln, cname) in chunks[1:]:
                    expr = f"(range_glue {expr} (of_checkTableRows (milpM {R_base} {N} {btag}_baseM {cuts_expr}) {N} {ltag}_rT {ltag}_tab {fuelN} {fuel_for(cln)} {clo} {cln} {cname}))"
                out.append(f"theorem {ltag}_htab : ∀ s, 0 ≤ s → s < 0 + {S} → ∀ c, c < {N} + 1 →\n"
                           f"    tabAt {ltag}_tab s c = milpM {R_base} {N} {btag}_baseM {cuts_expr} ({ltag}_rT.getD 0 s) c :=\n  {expr}\n")
                thm_l = f"{ltag}_thm"
                out.append(f"theorem {thm_l} :\n"
                           f"    ¬ ∃ x : Fin ({N} + 1) → Int,\n"
                           f"      RatFarkasFeasible {R_base} {N} (fun r => {btag}_baseKinds.getD .eq r) (fun r c => tabAt {btag}_baseM r c)\n"
                           f"        (braunDen {btag}_baseDens) (braunDen_pos {btag}_baseDens) (fun c => QRat.ofInt (x c)) ∧\n"
                           f"      SatisfiesCuts {N} {cuts_expr} x :=\n"
                           f"  milp_leaf_of_farkas {btag}_baseKinds {btag}_baseM {btag}_baseDens {cuts_expr}\n"
                           f"    (farkas_rat_of_checks (milpKind {R_base} {btag}_baseKinds) (milpM {R_base} {N} {btag}_baseM {cuts_expr})\n"
                           f"      (milpDen {R_base} {btag}_baseDens) (milpDen_pos {R_base} {btag}_baseDens)\n"
                           f"      {ltag}_rT {ltag}_aT {ltag}_tab {L_tot} (by decide +kernel) {fuelS} {fuelN} (by decide) {ltag}_core {ltag}_htab)\n")
                return thm_l

            vid = node["var_id"]
            sval = int(node["split_val"])
            vcol = resolve_var_col(vid)
            assert vcol > 0
            cuts_expr = cut_list_lean(cuts_col)
            l_thm = emit_node(node["le_branch"], path_cuts + [(vid, "<=", sval)], cuts_col + [(vcol, True, sval)], f"{ntag}_l")
            r_thm = emit_node(node["gt_branch"], path_cuts + [(vid, ">=", sval + 1)], cuts_col + [(vcol, False, sval + 1)], f"{ntag}_r")
            nthm = f"{ntag}_thm"
            out.append(f"theorem {nthm} :\n"
                       f"    ¬ ∃ x : Fin ({N} + 1) → Int,\n"
                       f"      RatFarkasFeasible {R_base} {N} (fun r => {btag}_baseKinds.getD .eq r) (fun r c => tabAt {btag}_baseM r c)\n"
                       f"        (braunDen {btag}_baseDens) (braunDen_pos {btag}_baseDens) (fun c => QRat.ofInt (x c)) ∧\n"
                       f"      SatisfiesCuts {N} {cuts_expr} x :=\n"
                       f"  milp_split_prepend _ {cuts_expr} ⟨{vcol}, by decide⟩ (by decide) {int_lit(sval)} {l_thm} {r_thm}\n")
            return nthm

        root_thm = emit_node(ob["branch_tree"], [], [], f"{btag}_root")
        b_final = f"farkas_{btag}_infeasible"
        out.append(f"theorem {b_final} :\n"
                   f"    ¬ ∃ x : Fin ({N} + 1) → Int,\n"
                   f"      RatFarkasFeasible {R_base} {N} (fun r => {btag}_baseKinds.getD .eq r) (fun r c => tabAt {btag}_baseM r c)\n"
                   f"        (braunDen {btag}_baseDens) (braunDen_pos {btag}_baseDens) (fun c => QRat.ofInt (x c)) :=\n"
                   f"  fun ⟨x, hx⟩ => {root_thm} ⟨x, hx, trivial⟩\n")
        br_thms.append(b_final)

    return "\n".join(out), br_thms


def emit_farkas_cert(tag: str, cert: Dict[str, Any], out_parts: List[str], out_thms: List[str],
                     sub_modules: List[Tuple[str, str]]) -> None:
    """Emit all Lean proofs for any promoted `farkas` certificate (including `sub_farkas_cuts`)."""
    prob = cert["problem"]
    sys_kind = prob.get("system", "macwilliams_shadow")
    # Recursively emit any proved zero_A sub_farkas_cuts first
    for w_str, sub_cert in sorted(prob.get("sub_farkas_cuts", {}).items(), key=lambda kv: int(kv[0])):
        emit_farkas_cert(f"{tag}_sub_{w_str}", sub_cert, out_parts, out_thms, sub_modules)

    if sys_kind == "macwilliams_shadow":
        q, n, k, d = int(prob["q"]), int(prob["n"]), int(prob["k"]), int(prob["d"])
        pure = bool(prob.get("pure", False) or prob.get("code_type") in ("pure", "type1_pure", "type2_pure", "qmds") or k == 0)
        if (prob.get("fixed_A") is None and prob.get("force_a_ge1_weight") is None
                and not prob.get("zero_A_indices") and prob.get("code_type", "general") in ("general", "pure", "qmds")):
            rows, kinds = qmds_farkas.build_rows(q, n, k, d, pure)
            q_nk = q ** (n - k)
            rmap = {"norm": (0, Fraction(1))}
            for j in range(1, n + 1):
                rmap[f"mw_{j}"] = (j, Fraction(1, q_nk))
            for j in range(n + 1):
                rmap[f"shadow_{j}"] = (n + 1 + j, Fraction(1, q_nk))
            u_vec = [Fraction(0)] * len(rows)
            if all(e["row_id"] in rmap for e in cert["dual_u"]):
                for e in cert["dual_u"]:
                    r_i, scale = rmap[e["row_id"]]
                    u_vec[r_i] += verify_all.parse_dual_val(e) * scale
                w = qmds_farkas.to_integer_multipliers(u_vec)
                ok_qmds, _ = qmds_farkas.check_farkas(rows, kinds, [Fraction(x) for x in w])
                if ok_qmds:
                    txt, thm = qlp_farkas_lean(tag, q, n, k, d, pure,
                                               [(r, w[r]) for r in range(len(w)) if w[r] != 0], rows)
                    out_parts.append(txt)
                    out_thms.append(thm)
                    return
        resolver, info = verify_all.build_macwilliams_shadow_resolver(prob)
        txt, _, thm = sparse_farkas_rat_lean(tag, resolver, len(info["active_A"]), cert["dual_u"])
        out_parts.append(txt)
        out_thms.append(thm)
        return

    if sys_kind == "hxrx_split_lp":
        resolver, info = verify_all.build_hxrx_split_lp_resolver(prob)
        txt, _, thm = sparse_farkas_rat_lean(tag, resolver, int(info["n_vars"]), cert["dual_u"])
        mod_name = f"Farkas_{tag}"
        hdr = ("import QecCert.Reflection.GeneralFarkasAndSDP\n\n"
               f"namespace QecCert.Audit\n\nopen QecCert\n\n")
        sub_modules.append((mod_name, hdr + txt + "\nend QecCert.Audit\n"))
        out_thms.append(thm)
        return

    if sys_kind == "rxry_split_lp":
        txt, thms = rxry_split_lp_lean_block(tag, cert)
        mod_name = f"Farkas_{tag}"
        hdr = ("import QecCert.Reflection.GeneralFarkasAndSDP\n\n"
               f"namespace QecCert.Audit\n\nopen QecCert\n\n")
        sub_modules.append((mod_name, hdr + txt + "\nend QecCert.Audit\n"))
        out_thms.extend(thms)
        return

    raise ValueError(f"Unsupported Farkas system '{sys_kind}'")


# ---------------------------------------------------------------------------
# 5. SDP LDL^T + Exact Weak-Duality Residual Certificates (`SDP_<tag>.lean`)
# ---------------------------------------------------------------------------

def _sdp_collect_terms(cert: Dict[str, Any], parsed_blocks: List[Tuple[Dict[str, Any], List[List[Fraction]]]]) -> Tuple[
    List[Fraction], List[Fraction], List[Tuple[Any, Dict[Any, List[Tuple[str, Tuple[int, ...], Fraction]]]]], Fraction
]:
    """Reconstruct exact (nu_ub_list, nu_eq_list, var_terms_list, alpha) for weak-duality residual checks."""
    prob = cert["problem"]
    variant = prob["variant"]
    n = int(prob["n"])
    C_tab = verify_all._comb_table(n)

    nu_ub_vals: List[Fraction] = []
    nu_eq_vals: List[Fraction] = []
    # var_key -> {("blk", b, ri, ci): coef, ("ub", i): coef, ("eq", j): coef}
    var_terms: Dict[Any, Dict[Tuple[Any, ...], Fraction]] = {"CONST": {}}

    def add_t(var_key: Any, term_key: Tuple[Any, ...], coef: Fraction) -> None:
        if coef == 0:
            return
        d = var_terms.setdefault(var_key, {})
        nv = d.get(term_key, Fraction(0)) + coef
        if nv == 0:
            d.pop(term_key, None)
        else:
            d[term_key] = nv

    if variant in ("munne_huber_general", "munne_huber_pure"):
        is_pure = (variant == "munne_huber_pure")
        delta = int(prob["d"])
        K_dim = int(prob["K_dim"]) if "K_dim" in prob else (1 << int(prob["k"]))
        scalars = cert["scalars"]
        C_vec = [verify_all.parse_frac(x) for x in scalars["C"]]
        Q_vec = [verify_all.parse_frac(x) for x in scalars["Q"]]
        a1_min = delta if is_pure else 1

        # nu_eq: 0..delta-1 -> -C[j], delta.. -> Q[m]
        c_eq_idx: Dict[int, int] = {}
        for j in range(delta):
            c_eq_idx[j] = len(nu_eq_vals)
            nu_eq_vals.append(-C_vec[j])
        q_eq_idx: Dict[int, int] = {}
        for m in range(1, n + 1):
            q_eq_idx[m] = len(nu_eq_vals)
            nu_eq_vals.append(Q_vec[m])

        # Normalized primal variables matching verify_all._verify_munne_huber_sdp:
        # "CONST" <-> x_{0,0,0,0}=1, ("A", i) <-> A_i = gamma(i,0,0,0) * x_{i,0,0,0},
        # ("orb", tp_diff, tr) <-> gamma * x_orb
        def orb_var(i: int, j: int, t: int, p: int) -> Optional[Tuple[Any, Fraction]]:
            if i == 0 and j == 0 and t == 0 and p == 0:
                return "CONST", Fraction(1)
            if (j == 0 and i >= 1 and t == 0 and p == 0) or (i == 0 and j >= 1 and t == 0 and p == 0):
                w = i + j
                return ("A", w), Fraction(1, verify_all.gamma_exact(n, 4, i, j, t, p, C_tab))
            if i == j and t == i and p == i and i >= 1:
                return ("A", i), Fraction(1, verify_all.gamma_exact(n, 4, i, j, t, p, C_tab))
            if (t - p) % 2 != 0:
                return None
            m_wt = i + j - t - p
            if i >= 1 and j >= 1 and m_wt >= 1:
                tr = tuple(sorted((i, j, m_wt)))
                if tr[0] < a1_min:
                    return None
                return ("orb", t - p, tr), Fraction(1, verify_all.gamma_exact(n, 4, i, j, t, p, C_tab))
            return None

        for b_idx, (blk, Y_mat) in enumerate(parsed_blocks):
            a, bk = int(blk["a"]), int(blk["k"])
            idxs = [int(x) for x in blk["indices"]]
            m_sz = len(idxs)
            for ri in range(m_sz):
                i = idxs[ri]
                for ci in range(ri, m_sz):
                    j = idxs[ci]
                    mult_sym = 1 if ri == ci else 2
                    for t in range(max(a, i + j - n), min(i, j) + 1):
                        for p in range(t + 1):
                            if i + j - t - p < 0 or i + j - t > n:
                                continue
                            ta = verify_all.tilde_alpha_exact(n, 4, i, j, t, p, a, bk, C_tab)
                            if ta == 0:
                                continue
                            ov = orb_var(i, j, t, p)
                            if ov is None:
                                # Excluded primal variable (t - p odd or min(i,j,m) < a1_min => x = 0)
                                continue
                            vkey, inv_g = ov
                            add_t(vkey, ("blk", b_idx, ri, ci), mult_sym * ta * inv_g)

        for j in range(delta):
            eid = c_eq_idx[j]
            for i in range(n + 1):
                coef = Fraction(K_dim * verify_all.krawtchouk(4, n, j, i), 1 << n) - (1 if i == j else 0)
                add_t("CONST" if i == 0 else ("A", i), ("eq", eid), coef)

        ratio = Fraction(1 << n, K_dim) - 2
        for m in range(1, n + 1):
            add_t(("A", m), ("eq", q_eq_idx[m]), -ratio)
        for i in range(1, n + 1):
            for j in range(1, n + 1):
                for t in range(max(0, i + j - n), min(i, j) + 1):
                    for p in range(t + 1):
                        if (t - p) % 2 == 0:
                            m_wt = i + j - t - p
                            tr = tuple(sorted((i, j, m_wt)))
                            if tr[0] >= a1_min:
                                add_t(("orb", t - p, tr), ("eq", q_eq_idx[m_wt]), Fraction(1))

        alpha_calc = verify_all.parse_frac(cert["dual_objective_alpha"])
    else:
        # conditioned_t1 / conditioned_t2 / gst_q3 / gst_q4
        q, k, d = int(prob["q"]), int(prob["k"]), int(prob["d"])
        qp, q_nk = q * q, q ** (n - k)
        fixed_A = prob.get("fixed_A")
        fixed_A_int = [int(x) for x in fixed_A] if fixed_A is not None else None
        fixed_B_int = [
            sum(verify_all.krawtchouk(qp, n, j, i) * fixed_A_int[i] for i in range(n + 1)) // q_nk
            for j in range(n + 1)
        ] if fixed_A_int is not None else None

        for b_idx, (blk, Y_mat) in enumerate(parsed_blocks):
            kind = blk.get("kind", "primary")
            a, bk = int(blk["a"]), int(blk["k"])
            idxs = [int(x) for x in blk["indices"]]
            m_sz = len(idxs)
            for ri in range(m_sz):
                i = idxs[ri]
                for ci in range(ri, m_sz):
                    j = idxs[ci]
                    mult_sym = 1 if ri == ci else 2
                    for t in range(max(a, i + j - n), min(i, j) + 1):
                        for p in range(t + 1):
                            if i + j - t - p < 0 or i + j - t > n:
                                continue
                            ta = verify_all.tilde_alpha_exact(n, qp, i, j, t, p, a, bk, C_tab)
                            if ta == 0:
                                continue
                            if kind == "primary":
                                add_t(("x", i, j, t, p), ("blk", b_idx, ri, ci), mult_sym * ta)
                            elif kind in ("complement", "comp_x", "comp_y"):
                                fam = "y" if kind == "comp_y" else "x"
                                m_wt = i + j - t - p
                                add_t((fam, m_wt, 0, 0, 0), ("blk", b_idx, ri, ci), mult_sym * ta)
                                add_t((fam, i, j, t, p), ("blk", b_idx, ri, ci), -mult_sym * ta)
                            elif kind == "joint_primary":
                                add_t(("x", i, j, t, p), ("blk", b_idx, ri, ci), mult_sym * ta)
                                add_t(("y", i, j, t, p), ("blk", b_idx, m_sz + ri, m_sz + ci), mult_sym * ta)
                                add_t(("z", i, j, t, p), ("blk", b_idx, ri, m_sz + ci), 2 * ta)
                                if ri != ci:
                                    ta_ji = verify_all.tilde_alpha_exact(n, qp, j, i, t, p, a, bk, C_tab)
                                    if ta_ji != 0:
                                        add_t(("z", j, i, t, p), ("blk", b_idx, ci, m_sz + ri), 2 * ta_ji)

        def add_A(term_key: Tuple[Any, ...], w: int, coef: Fraction) -> None:
            if w == 0:
                add_t("CONST", term_key, coef)
            elif fixed_A_int is not None:
                add_t("CONST", term_key, coef * fixed_A_int[w])
            else:
                add_t(("A", w), term_key, coef)

        def add_B(term_key: Tuple[Any, ...], j: int, coef: Fraction) -> None:
            if fixed_B_int is not None:
                add_t("CONST", term_key, coef * fixed_B_int[j])
            else:
                add_t("CONST", term_key, coef * Fraction(verify_all.krawtchouk(qp, n, j, 0), q_nk))
                for w in range(1, n + 1):
                    add_t(("A", w), term_key, coef * Fraction(verify_all.krawtchouk(qp, n, j, w), q_nk))

        sd14_coeffs = {7: (920928, -1), 8: (-6422472, 7), 9: (19355504, -21),
                       10: (-31944192, 35), 11: (32826528, -35), 12: (-17998512, 21), 13: (8045184, -7)}
        scalars = cert.get("scalars", {})
        for rid, rval in scalars.get("nu_eq", {}).items():
            u = verify_all.parse_frac(rval)
            if u == 0:
                continue
            eid = len(nu_eq_vals)
            nu_eq_vals.append(u)
            tk = ("eq", eid)
            if rid.startswith("x00_") or rid.startswith("y00_") or rid.startswith("z00_"):
                fam, i = rid[0], int(rid[4:])
                g0 = verify_all.gamma_exact(n, qp, i, 0, 0, 0, C_tab)
                add_t((fam, i, 0, 0, 0), tk, Fraction(1))
                (add_B if fam == "y" else add_A)(tk, i, Fraction(-1, g0))
            elif rid.startswith("z0j_"):
                j = int(rid[4:])
                g0 = verify_all.gamma_exact(n, qp, 0, j, 0, 0, C_tab)
                add_t(("z", 0, j, 0, 0), tk, Fraction(1))
                add_B(tk, j, Fraction(-1, g0))
            elif rid.startswith("tpo_zero_") or rid.startswith("t2_z_tpo_zero_"):
                is_z = rid.startswith("t2_z_tpo_zero_")
                i, j, t, p = map(int, rid.split("_")[-4:])
                add_t(("z" if is_z else "x", i, j, t, p), tk, Fraction(1))
            elif rid.startswith("sym_s3_"):
                m_re = re.fullmatch(r"sym_s3_(\d+)_(\d+)_(\d+)_(\d+)_to_(\d+)_(\d+)_(\d+)_(\d+)", rid)
                i, j, t, p, ip, jp, tp, pp = map(int, m_re.groups())
                add_t(("x", i, j, t, p), tk, Fraction(1))
                add_t(("x", ip, jp, tp, pp), tk, Fraction(-1))
            elif rid.startswith("sym_tr_"):
                i, j, t, p = map(int, rid[7:].split("_"))
                add_t(("x", i, j, t, p), tk, Fraction(1))
                add_t(("x", j, i, t, p), tk, Fraction(-1))
            elif rid.startswith("gst_s3sum_"):
                m_re = re.fullmatch(r"gst_s3sum_(\d+)_(\d+)_(\d+)_to_(\d+)_(\d+)_(\d+)", rid)
                i1, j1, m1, i2, j2, m2 = map(int, m_re.groups())
                for t in range(min(i1, j1) + 1):
                    p = i1 + j1 - m1 - t
                    if 0 <= p <= t <= i1 <= n and t <= j1 <= n and i1 + j1 - t <= n and m1 >= 0:
                        add_t(("x", i1, j1, t, p), tk, Fraction(verify_all.gamma_exact(n, qp, i1, j1, t, p, C_tab)))
                for t in range(min(i2, j2) + 1):
                    p = i2 + j2 - m2 - t
                    if 0 <= p <= t <= i2 <= n and t <= j2 <= n and i2 + j2 - t <= n and m2 >= 0:
                        add_t(("x", i2, j2, t, p), tk, Fraction(-verify_all.gamma_exact(n, qp, i2, j2, t, p, C_tab)))
            elif rid.startswith("marg_") or rid.startswith("t2_z_marg_") or rid.startswith("t2_y_marg_"):
                if rid.startswith("t2_z_marg_"):
                    fam, m_wt = "z", int(rid[10:])
                elif rid.startswith("t2_y_marg_"):
                    fam, m_wt = "y", int(rid[10:])
                else:
                    fam, m_wt = "x", int(rid[5:])
                for i in range(n + 1):
                    for j in range(n + 1):
                        for t in range(max(0, i + j - n), min(i, j) + 1):
                            p = i + j - m_wt - t
                            if 0 <= p <= t:
                                add_t((fam, i, j, t, p), tk, Fraction(verify_all.gamma_exact(n, qp, i, j, t, p, C_tab)))
                if fam == "x":
                    add_A(tk, m_wt, Fraction(-q_nk))
                elif fam == "z":
                    add_B(tk, m_wt, Fraction(-q_nk))
                else:
                    add_B(tk, m_wt, Fraction(-(q ** (n + k))))
            elif rid == "a1_zero":
                add_A(tk, 1, Fraction(1))
            elif rid.startswith("sd_14_link_"):
                w = int(rid[11:])
                c0, c14 = sd14_coeffs[w]
                add_A(tk, w, Fraction(1))
                add_t("CONST", tk, Fraction(-c0))
                add_A(tk, 14, Fraction(-c14))
            elif rid.startswith("kl_eq_"):
                j = int(rid[6:])
                add_B(tk, j, Fraction(1))
                add_A(tk, j, Fraction(-1))
            else:
                raise ValueError(f"Unknown nu_eq row_id '{rid}'")

        for rid, rval in scalars.get("nu_ub", {}).items():
            u = verify_all.parse_frac(rval)
            assert u >= 0, f"Negative nu_ub {u} on {rid}"
            if u == 0:
                continue
            uid = len(nu_ub_vals)
            nu_ub_vals.append(u)
            tk = ("ub", uid)
            if rid.startswith("box_lb_"):
                i, j, t, p = map(int, rid[7:].split("_"))
                add_t(("x", i, j, t, p), tk, Fraction(1))
            elif rid.startswith("box_ub_i_") or rid.startswith("box_ub_j_") or rid.startswith("box_ub_m_"):
                which = rid[7]
                i, j, t, p = map(int, rid[9:].split("_"))
                w_ref = i if which == "i" else (j if which == "j" else (i + j - t - p))
                add_t(("x", w_ref, 0, 0, 0), tk, Fraction(1))
                add_t(("x", i, j, t, p), tk, Fraction(-1))
            elif rid.startswith("t2_inc_xz_") or rid.startswith("t2_inc_zy_"):
                is_xz = rid.startswith("t2_inc_xz_")
                i, j, t, p = map(int, rid[10:].split("_"))
                hi, lo = ("z", "x") if is_xz else ("y", "z")
                add_t((hi, i, j, t, p), tk, Fraction(1))
                add_t((lo, i, j, t, p), tk, Fraction(-1))
            elif rid.startswith("kl_ge_"):
                j = int(rid[6:])
                add_B(tk, j, Fraction(1))
                add_A(tk, j, Fraction(-1))
            elif rid.startswith("shadow_"):
                j = int(rid[7:])
                add_A(tk, 0, Fraction(verify_all.krawtchouk(qp, n, j, 0), q_nk))
                for w in range(1, n + 1):
                    add_A(tk, w, Fraction((-1) ** w, (q - 1) ** w) * Fraction(verify_all.krawtchouk(qp, n, j, w), q_nk))
            elif rid.startswith("q3_anti_"):
                i = int(rid[8:])
                add_t(("x", i, i, i, 0), tk, Fraction(verify_all.gamma_exact(n, qp, i, i, i, 0, C_tab)))
                add_A(tk, i, Fraction(-1))
            elif rid == "sd_a14_lb":
                add_A(tk, 14, Fraction(1))
                add_t("CONST", tk, Fraction(-919104))
            elif rid == "sd_a14_ub":
                add_t("CONST", tk, Fraction(920928))
                add_A(tk, 14, Fraction(-1))
            else:
                raise ValueError(f"Unknown nu_ub row_id '{rid}'")

        alpha_calc = verify_all.parse_frac(cert["dual_objective_alpha"])

    # Verify sums per variable
    active_vars: List[Tuple[Any, List[Tuple[Tuple[Any, ...], Fraction]]]] = []
    other_keys = sorted((vk for vk in var_terms if vk != "CONST" and var_terms[vk]), key=lambda k: repr(k))
    ordered_keys: List[Any] = ["CONST"] + other_keys

    def term_eval(tk: Tuple[Any, ...], coef: Fraction) -> Fraction:
        if tk[0] == "blk":
            _, b, ri, ci = tk
            return parsed_blocks[b][1][ri][ci] * coef
        if tk[0] == "ub":
            return nu_ub_vals[tk[1]] * coef
        return nu_eq_vals[tk[1]] * coef

    for idx_v, vk in enumerate(ordered_keys):
        tlist = sorted(var_terms[vk].items(), key=lambda kv: repr(kv[0]))
        s_val = sum((term_eval(tk, cf) for tk, cf in tlist), Fraction(0))
        expected = -alpha_calc if idx_v == 0 else Fraction(0)
        assert s_val == expected, f"Residual mismatch at var {vk}: got {s_val}, expected {expected}"
        active_vars.append((vk, tlist))

    return nu_ub_vals, nu_eq_vals, active_vars, alpha_calc


def rat_pair_lit(x: Fraction) -> str:
    return f"({int_lit(x.numerator)}, {x.denominator})"


def sdp_lean_module(tag: str, cert: Dict[str, Any], blk_chunk: int = 2, var_chunk: int = 120) -> Tuple[str, str, List[str]]:
    """Generate dedicated submodule `Audit/SDP_{tag}.lean` proving RatPair LDL^T PSD + exact weak duality."""
    blocks = cert["ldlt_blocks"]
    parsed_blocks: List[Tuple[Dict[str, Any], List[List[Fraction]]]] = []
    out = ["import QecCert.Reflection.GeneralFarkasAndSDP\n",
           f"/-! ### SDP Weak-Duality + `LDLᵀ` Certificate `{tag}` ({len(blocks)} blocks) -/\n",
           "namespace QecCert.Audit\n\nopen QecCert\n"]

    m_list, fuel_list = [], []
    Yt_names, Lt_names, Dt_names = [], [], []
    for idx, blk in enumerate(blocks):
        bid = sanitize_ident(blk.get("id", f"blk_{idx}"))
        btag = f"{tag}_{bid}"
        Y_f = [[verify_all.parse_frac(x) for x in row] for row in blk["Y"]]
        L_f = [[verify_all.parse_frac(x) for x in row] for row in blk["L"]]
        D_f = [verify_all.parse_frac(x) for x in blk["D"]]
        parsed_blocks.append((blk, Y_f))
        m = len(Y_f)
        fuel = fuel_for(m)
        m_list.append(m); fuel_list.append(fuel)
        out.append(f"def {btag}_Yt : Braun (Braun RatPair) := {braun(Y_f, lambda r: braun(r, rat_pair_lit))}")
        out.append(f"def {btag}_Lt : Braun (Braun RatPair) := {braun(L_f, lambda r: braun(r, rat_pair_lit))}")
        out.append(f"def {btag}_Dt : Braun RatPair := {braun(D_f, rat_pair_lit)}")
        Yt_names.append(f"{btag}_Yt"); Lt_names.append(f"{btag}_Lt"); Dt_names.append(f"{btag}_Dt")

    numBlocks = len(blocks)
    out.append(f"def {tag}_mT : Braun Nat := {braun(m_list, nat_lit)}")
    out.append(f"def {tag}_fuelT : Braun Nat := {braun(fuel_list, nat_lit)}")
    out.append(f"def {tag}_YtT : Braun (Braun (Braun RatPair)) := {braun(Yt_names, lambda s: s)}")
    out.append(f"def {tag}_LtT : Braun (Braun (Braun RatPair)) := {braun(Lt_names, lambda s: s)}")
    out.append(f"def {tag}_DtT : Braun (Braun RatPair) := {braun(Dt_names, lambda s: s)}\n")

    # Chunked LDL^T checks (RatPair arithmetic with Nat.gcd normalization)
    b_chunks = []
    lo = 0
    while lo < numBlocks:
        ln = min(blk_chunk, numBlocks - lo)
        cname = f"{tag}_ldlt_{lo}"
        out.append(f"theorem {cname} : allRange (checkLDLTAt {tag}_mT {tag}_fuelT {tag}_YtT {tag}_LtT {tag}_DtT) {fuel_for(ln)} {lo} {ln} = true := by decide +kernel")
        b_chunks.append((lo, ln, cname))
        lo += ln
    expr_b = f"(of_allRange _ {fuel_for(b_chunks[0][1])} {b_chunks[0][0]} {b_chunks[0][1]} {b_chunks[0][2]})"
    for (clo, cln, cname) in b_chunks[1:]:
        expr_b = f"(range_glue {expr_b} (of_allRange _ {fuel_for(cln)} {clo} {cln} {cname}))"
    out.append(f"theorem {tag}_hLDLT : ∀ b, 0 ≤ b → b < 0 + {numBlocks} →\n"
               f"    checkLDLTAt {tag}_mT {tag}_fuelT {tag}_YtT {tag}_LtT {tag}_DtT b = true :=\n  {expr_b}\n")

    # Weak-duality residuals
    nu_ub_vals, nu_eq_vals, active_vars, alpha_calc = _sdp_collect_terms(cert, parsed_blocks)
    nUb, nEq = len(nu_ub_vals), len(nu_eq_vals)
    V = len(active_vars) - 1
    assert alpha_calc > 0

    def term_lit(tk: Tuple[Any, ...], cf: Fraction) -> str:
        cstr = rat_pair_lit(cf)
        if tk[0] == "blk":
            _, b, ri, ci = tk
            return f"(.blk {b} {ri} {ci} {cstr})"
        if tk[0] == "ub":
            return f"(.ub {tk[1]} {cstr})"
        return f"(.eq {tk[1]} {cstr})"

    terms_strs = ["[" + ", ".join(term_lit(tk, cf) for tk, cf in tlist) + "]" for _, tlist in active_vars]

    out.append(f"def {tag}_ubT : Braun RatPair := {braun(nu_ub_vals, rat_pair_lit)}")
    out.append(f"def {tag}_eqT : Braun RatPair := {braun(nu_eq_vals, rat_pair_lit)}")
    out.append(f"def {tag}_termsT : Braun (List SDPTerm) := {braun(terms_strs, lambda s: s)}\n")

    if nUb > 0:
        out.append(f"theorem {tag}_ub_ok : allRange (fun i => decide (0 ≤ ({tag}_ubT.getD (0, 1) i).1)) {fuel_for(nUb)} 0 {nUb} = true := by decide +kernel")
        out.append(f"theorem {tag}_hUbPos : ∀ i, i < {nUb} → 0 ≤ ({tag}_ubT.getD (0, 1) i).1 :=\n"
                   f"  fun i hi => of_decide_eq_true (forall_lt_of_allRange (fun i => decide (0 ≤ ({tag}_ubT.getD (0, 1) i).1)) {fuel_for(nUb)} {nUb} {tag}_ub_ok i hi)\n")
    else:
        out.append(f"theorem {tag}_hUbPos : ∀ i, i < 0 → 0 ≤ ({tag}_ubT.getD (0, 1) i).1 := fun _ hi => absurd hi (Nat.not_lt_zero _)\n")

    alpha_lit = rat_pair_lit(alpha_calc)
    v_chunks = []
    lo = 0
    v_total = V + 1
    while lo < v_total:
        ln = min(var_chunk, v_total - lo)
        cname = f"{tag}_res_{lo}"
        out.append(f"theorem {cname} : allRange (checkSDPResidAt (fun b ri ci => ratTabAt ({tag}_YtT.getD Braun.empty b) ri ci)\n"
                   f"    ({tag}_ubT.getD (0, 1)) ({tag}_eqT.getD (0, 1)) {tag}_termsT {alpha_lit}) {fuel_for(ln)} {lo} {ln} = true := by decide +kernel")
        v_chunks.append((lo, ln, cname))
        lo += ln
    expr_v = f"(of_allRange _ {fuel_for(v_chunks[0][1])} {v_chunks[0][0]} {v_chunks[0][1]} {v_chunks[0][2]})"
    for (clo, cln, cname) in v_chunks[1:]:
        expr_v = f"(range_glue {expr_v} (of_allRange _ {fuel_for(cln)} {clo} {cln} {cname}))"
    out.append(f"theorem {tag}_hResid : ∀ v, 0 ≤ v → v < 0 + {v_total} →\n"
               f"    checkSDPResidAt (fun b ri ci => ratTabAt ({tag}_YtT.getD Braun.empty b) ri ci)\n"
               f"      ({tag}_ubT.getD (0, 1)) ({tag}_eqT.getD (0, 1)) {tag}_termsT {alpha_lit} v = true :=\n  {expr_v}\n")

    thm = f"sdp_{tag}_infeasible"
    out.append(f"/-- **Kernel-checked SDP `LDLᵀ` + exact weak-duality refutation `{tag}` (`alpha = {alpha_calc}`).** -/\n"
               f"theorem {thm} :\n"
               f"    let m : Fin {numBlocks} → Nat := fun b => {tag}_mT.getD 0 b.val\n"
               f"    let Y3 : Nat → Nat → Nat → ℚ := fun b ri ci => ratToQ (ratTabAt ({tag}_YtT.getD Braun.empty b) ri ci)\n"
               f"    let nuUb3 : Nat → ℚ := fun i => ratToQ ({tag}_ubT.getD (0, 1) i)\n"
               f"    let nuEq3 : Nat → ℚ := fun j => ratToQ ({tag}_eqT.getD (0, 1) j)\n"
               f"    let Y : (b : Fin {numBlocks}) → Fin (m b) → Fin (m b) → ℚ := fun b i j => Y3 b.val i.val j.val\n"
               f"    ¬ ∃ (x : Fin ({V} + 1) → ℚ)\n"
               f"        (rk : Fin {numBlocks} → Nat)\n"
               f"        (B : (b : Fin {numBlocks}) → Fin (rk b) → Fin (m b) → ℚ)\n"
               f"        (U : Fin {nUb} → ℚ)\n"
               f"        (E : Fin {nEq} → ℚ),\n"
               f"      x ⟨0, Nat.zero_lt_succ {V}⟩ = 1 ∧\n"
               f"      (∀ i, (0 : ℚ) ≤ U i) ∧\n"
               f"      (∀ j, E j = 0) ∧\n"
               f"      (finSum (fun b => gramInner (B b) (Y b)) +\n"
               f"       finSum (fun i => nuUb3 i.val * U i) +\n"
               f"       finSum (fun j => nuEq3 j.val * E j) =\n"
               f"       finSum (fun v : Fin ({V} + 1) =>\n"
               f"         x v * evalListSDPTerms Y3 nuUb3 nuEq3 ({tag}_termsT.getD [] v.val))) :=\n"
               f"  sdp_weak_duality_of_checks (numBlocks := {numBlocks}) (nUb := {nUb}) (nEq := {nEq}) (V := {V})\n"
               f"    {tag}_mT {tag}_fuelT {tag}_YtT {tag}_LtT {tag}_DtT\n"
               f"    {tag}_ubT {tag}_eqT {tag}_termsT {alpha_lit} (by decide +kernel)\n"
               f"    (fun b hb => {tag}_hLDLT b (Nat.zero_le _) (by omega))\n"
               f"    {tag}_hUbPos (fun v hv => {tag}_hResid v (Nat.zero_le _) (by omega))\n")
    out.append("end QecCert.Audit\n")
    mod_name = f"SDP_{tag}"
    return mod_name, "\n".join(out), [thm]


# ---------------------------------------------------------------------------
# CLI Driver
# ---------------------------------------------------------------------------

def main() -> int:
    ap = argparse.ArgumentParser(description="Generate QecCert Audit Lean modules")
    ap.add_argument("--cert-dir", type=Path, default=CERT_DIR,
                    help="Directory containing promoted *.json certificates (default: certificates/)")
    ap.add_argument("--include-benchmarks", action="store_true",
                    help="Also generate Audit/Benchmarks.lean covering compute/benchmarks/sanity_*.json")
    ap.add_argument("--only-hg-n", type=int, nargs="*", default=None)
    args = ap.parse_args()

    AUDIT_DIR.mkdir(parents=True, exist_ok=True)
    for old in AUDIT_DIR.glob("*.lean"):
        old.unlink()
    summary: Dict[str, Any] = {}
    imports = []

    # 1. Huber–Grassl q = 5 QMDS
    hg_txt, hg_thms = gen_hg_q5(args.only_hg_n)
    (AUDIT_DIR / "HuberGrasslQ5.lean").write_text(hg_txt)
    imports.append("QecCert.Audit.HuberGrasslQ5")
    summary["HuberGrasslQ5"] = hg_thms

    # 2. Promoted certificates in cert_dir/*.json
    farkas_parts = []
    stab_thms, cws_thms, sdp_thms, farkas_thms = [], [], [], []
    stab_submods: List[Tuple[str, str]] = []
    cws_submods: List[Tuple[str, str]] = []
    farkas_submods: List[Tuple[str, str]] = []
    sdp_submods: List[Tuple[str, str, List[str]]] = []

    cert_files = sorted(args.cert_dir.glob("*.json")) if args.cert_dir.exists() else []
    for p in cert_files:
        cert = json.load(open(p))
        ctype = cert.get("certificate_type")
        tag = sanitize_ident(p.stem)
        if ctype == "stabilizer":
            txt, thms = stabilizer_lean_block(tag, cert, exhaustive_dist=True)
            mod_name = f"Stab_{tag}"
            hdr = ("import QecCert.Reflection.Stabilizer\nimport QecCert.Reflection.StabilizerDistance\n\n"
                   "namespace QecCert.Audit\n\nopen QecCert\n\n")
            stab_submods.append((mod_name, hdr + txt + "\nend QecCert.Audit\n"))
            stab_thms.extend(thms)
        elif ctype == "cws":
            txt, thms = cws_lean_block(tag, cert)
            mod_name = f"CWS_{tag}"
            hdr = "import QecCert.Reflection.CWS\n\nnamespace QecCert.Audit\n\nopen QecCert\n\n"
            cws_submods.append((mod_name, hdr + txt + "\nend QecCert.Audit\n"))
            cws_thms.extend(thms)
        elif ctype == "sdp":
            mod_name, txt, thms = sdp_lean_module(tag, cert)
            sdp_submods.append((mod_name, txt, thms))
            sdp_thms.extend(thms)
        elif ctype == "farkas":
            emit_farkas_cert(tag, cert, farkas_parts, farkas_thms, farkas_submods)

    if stab_submods:
        stab_imps = []
        for mod_name, txt in stab_submods:
            (AUDIT_DIR / f"{mod_name}.lean").write_text(txt)
            stab_imps.append(f"import QecCert.Audit.{mod_name}")
        (AUDIT_DIR / "Stabilizer.lean").write_text("\n".join(stab_imps) + "\n")
        imports.append("QecCert.Audit.Stabilizer")
        summary["Stabilizer"] = stab_thms
    if cws_submods:
        cws_imps = []
        for mod_name, txt in cws_submods:
            (AUDIT_DIR / f"{mod_name}.lean").write_text(txt)
            cws_imps.append(f"import QecCert.Audit.{mod_name}")
        (AUDIT_DIR / "CWS.lean").write_text("\n".join(cws_imps) + "\n")
        imports.append("QecCert.Audit.CWS")
        summary["CWS"] = cws_thms
    if sdp_submods:
        sdp_imps = []
        for mod_name, txt, _ in sdp_submods:
            (AUDIT_DIR / f"{mod_name}.lean").write_text(txt)
            sdp_imps.append(f"import QecCert.Audit.{mod_name}")
        (AUDIT_DIR / "SDP.lean").write_text("\n".join(sdp_imps) + "\n")
        imports.append("QecCert.Audit.SDP")
        summary["SDP"] = sdp_thms
    if farkas_parts or farkas_submods:
        f_imps = ["import QecCert.Reflection.GeneralFarkasAndSDP"]
        for mod_name, txt in farkas_submods:
            (AUDIT_DIR / f"{mod_name}.lean").write_text(txt)
            f_imps.append(f"import QecCert.Audit.{mod_name}")
        hdr = "\n".join(f_imps) + "\n\nnamespace QecCert.Audit\n\nopen QecCert\n\n"
        (AUDIT_DIR / "Farkas.lean").write_text(hdr + "\n".join(farkas_parts) + "\nend QecCert.Audit\n")
        imports.append("QecCert.Audit.Farkas")
        summary["Farkas"] = farkas_thms

    # 3. Optional calibration benchmarks (for Gate M1 verification)
    if args.include_benchmarks and BENCH_DIR.exists():
        b_parts, b_thms = [], []
        for p in sorted(BENCH_DIR.glob("sanity_*.json")):
            cert = json.load(open(p))
            ctype = cert.get("certificate_type")
            tag = sanitize_ident(p.stem)
            if ctype == "stabilizer":
                txt, thms = stabilizer_lean_block(tag, cert, exhaustive_dist=True)
                b_parts.append(txt); b_thms.extend(thms)
            elif ctype == "cws":
                txt, thms = cws_lean_block(tag, cert)
                b_parts.append(txt); b_thms.extend(thms)
        if b_parts:
            hdr = ("import QecCert.Reflection.Stabilizer\n"
                   "import QecCert.Reflection.StabilizerDistance\n"
                   "import QecCert.Reflection.CWS\n\n"
                   "namespace QecCert.Audit\n\nopen QecCert\n\n")
            (AUDIT_DIR / "Benchmarks.lean").write_text(hdr + "\n".join(b_parts) + "\nend QecCert.Audit\n")
            imports.append("QecCert.Audit.Benchmarks")
            summary["Benchmarks"] = b_thms

    audit_root = "\n".join(f"import {imp}" for imp in imports) + (
        "\n\n/-!\n# QecCert kernel audit (root)\n\n"
        "Generated by `lean/generate_audit.py` — do not edit by hand.\n"
        "Every theorem is checked by Lean's kernel (`decide +kernel`); no `sorry`, no custom axioms, no `native_decide`.\n-/\n"
    )
    (LEAN_PKG / "QecCert" / "Audit.lean").write_text(audit_root)
    json.dump(summary, open(AUDIT_DIR / "theorems.json", "w"), indent=1)
    print(f"Generated Audit.lean with imports={imports}", file=sys.stderr)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

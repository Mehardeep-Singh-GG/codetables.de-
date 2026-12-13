# Machine-Checked Nonbinary Quantum Stabilizer Records and Exact Verification for Open Parameters on `codetables.de`

[![Lean 4 & Certificate Verification](https://github.com/Mehardeep-Singh-GG/codetables.de-/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/Mehardeep-Singh-GG/codetables.de-/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25161349.svg)](https://doi.org/10.5281/zenodo.25161349)

**Authors:** Mehardeep Singh (Shri Chaitanaya Educational Institutions, Chandigarh) and Gurarpit Singh (Vivekananda Institute of Professional Studies (VIPS-TC), GGSIPU, Delhi)  
**Manuscript:** [`paper/main.pdf`](paper/main.pdf) (28 pages, compiled from [`paper/main.tex`](paper/main.tex))

## Overview

This repository archives the manuscript, machine-checkable stabilizer certificates, standalone **Lean 4.16.0** formal verification library (`QecCert`, zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms), exact C++20/Python meet-in-the-middle distance verifiers, Magma verification scripts, and exact rational bound benchmarks accompanying the paper:

> **Machine-Checked Nonbinary Quantum Stabilizer Records and Exact Verification for Open Parameters on `codetables.de`**

### Seven Verified New Record Stabilizer Codes

| Code Parameters | Prior `codetables.de` Bounds | New Distance | Exact C++20 MITM Vectors Checked | Lean 4.16.0 Formal Proof |
| :--- | :---: | :---: | :--- | :--- |
| $[[56, 35, 7]]_4$ | $[6, 10]$ | **7** (pure) | $93{,}902{,}340$ L / $93{,}902{,}340$ R | `stab_stab_q4_n56_k35_d7_gen_and_witness` |
| $[[57, 36, 7]]_4$ | $[6, 10]$ | **7** (pure) | $99{,}112{,}455$ L / $99{,}112{,}455$ R | `stab_stab_q4_n57_k36_d7_gen_and_witness` |
| $[[58, 37, 7]]_4$ | $[6, 10]$ | **7** (pure) | $104{,}511{,}795$ L / $104{,}511{,}795$ R | `stab_stab_q4_n58_k37_d7_gen_and_witness` |
| $[[57, 32, 8]]_4$ | $[7, 12]$ | **8** (pure) | $99{,}112{,}455$ L / $20{,}096{,}493{,}705$ R | `stab_stab_q4_n57_k32_d8_gen_and_witness` |
| $[[70, 49, 7]]_5$ | $[6, 11]$ | **7** (pure) | $189{,}529{,}620$ L / $189{,}529{,}620$ R | `stab_stab_q5_n70_k49_d7_gen_and_witness` |
| $[[73, 52, 7]]_5$ | $[6, 11]$ | **7** (pure) | $215{,}328{,}246$ L / $215{,}328{,}246$ R | `stab_stab_q5_n73_k52_d7_gen_and_witness` |
| $[[76, 55, 7]]_5$ | $[6, 11]$ | **7** (pure) | $243{,}367{,}656$ L / $243{,}367{,}656$ R | `stab_stab_q5_n76_k55_d7_gen_and_witness` |

## Repository Layout

- `paper/` — Complete LaTeX source (`main.tex`, `refs.bib`), 4 vector PDF figures (`figures/*.pdf`), and compiled manuscript (`main.pdf`).
- `certificates/` — All 7 promoted JSON stabilizer certificates (`stab_*.json`), `SHA256SUMS.txt`, and exact Python/C++20 clean-room distance verifier (`verify_all.py`, `verify_distance.cpp`).
- `lean/QecCert/` — Standalone **Lean 4.16.0** formalization (`21` files, `10,802` lines, `0 sorry`, `0 native_decide`, `0` custom axioms, `0` Mathlib) verifying symplectic isotropy, full rank, and weight-$d$ logical witnesses for all 7 promoted codes, 6 Huber–Grassl $q=5$ QMDS nonexistence certificates (`HuberGrasslQ5`), and 8 calibration benchmarks.
- `codetables_submission/` — Ready-to-run Magma verification script (`verify_stabilizer_codes.magma`), generator exporter (`export_magma.py`), Error Correction Zoo update note (`eczoo_update_note.md`), and manifest (`SUBMISSION_MANIFEST.json`).
- `benchmarks/` — Exact rational LP/SDP calibration certificates (`compute/benchmarks/*.json`).

## Independent Verification

### 1. Lean 4.16.0 Formal Kernel Verification (Zero Mathlib)

Requires [Lean 4.16.0](https://github.com/leanprover/lean4) (managed automatically via `elan` and `lean/QecCert/lean-toolchain`):

```bash
cd lean/QecCert
lake build QecCert --wfail
```

### 2. Exact C++20 / Python Distance Verification

Compile the exact C++20 meet-in-the-middle distance verifier and verify any certificate:

```bash
cd certificates
c++ -std=c++20 -O3 -pthread verify_distance.cpp -o verify_distance
shasum -a 256 -c SHA256SUMS.txt
python3 verify_all.py stab_q4_n56_k35_d7.json
```

### 3. Magma Verification (`codetables.de`)

```bash
magma codetables_submission/verify_stabilizer_codes.magma
```

## Citation

```bibtex
@misc{singh2026codetables,
  author       = {Mehardeep Singh and Gurarpit Singh},
  title        = {Machine-Checked Nonbinary Quantum Stabilizer Records and Exact Verification for Open Parameters on \texttt{codetables.de}},
  year         = {2026},
  doi          = {10.5281/zenodo.25161349},
  howpublished = {\url{https://github.com/Mehardeep-Singh-GG/codetables.de-}}
}
```

## License

MIT License (see [`LICENSE`](LICENSE)).

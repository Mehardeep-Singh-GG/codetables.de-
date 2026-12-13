# Submission Packet for `codetables.de` and the Error Correction Zoo

- **Authors:**
  - **Mehardeep Singh** — *Shri Chaitanaya Educational Institutions, Chandigarh*
  - **Gurarpit Singh** — *VIPS IPU Delhi*

## 1. Seven Verified New Record Stabilizer Codes

Every code below strictly improves the constructive lower bound $d_L(n, k)$ over the live `codetables.de` baseline snapshot (retrieved 11 December 2026) and was screened against 192 indexed 2024–2026 arXiv preprints (`quant-ph`, `cs.IT`, `math.CO`), verified by independent exact finite-field C++20 disjoint-support meet-in-the-middle dual enumeration (`d = d_perp`, `is_pure = true`), and kernel-checked for generator rank, trace-symplectic self-orthogonality, and explicit weight-$d$ logical witness in Lean 4.16.0 (`QecCert`).

| Code `[[n, k, d]]_q` | Previous `codetables.de` `[d_L, d_U]` | Verified `d = d_perp` | Clean-Room MITM Checked (`L / R`) | Certificate File | SHA-256 |
|---|---:|---:|---:|---|---|
| `[[56, 35, 7]]_4` | `[6, 10]` | `7` (pure) | `93,902,340 / 93,902,340` | `stab_q4_n56_k35_d7.json` | `5e69edc1f2e42592bd624893e447c7f8db0665dc6757e5eb5f525b2271b9f209` |
| `[[57, 36, 7]]_4` | `[6, 10]` | `7` (pure) | `99,112,455 / 99,112,455` | `stab_q4_n57_k36_d7.json` | `80275531672793102e843383558dd9ef040a03138d9f938d393248a6c3ce7dea` |
| `[[58, 37, 7]]_4` | `[6, 10]` | `7` (pure) | `104,511,795 / 104,511,795` | `stab_q4_n58_k37_d7.json` | `f687779dec704bf83fb6c413246178865481483cee713ba6b8cc50cddea22af6` |
| `[[57, 32, 8]]_4` | `[7, 12]` | `8` (pure) | `99,112,455 / 20,096,493,705` | `stab_q4_n57_k32_d8.json` | `f27331c332cd0f1823a74ccd3940ddb1a6cb9a994ab526ae44f1f9a7f8d1609e` |
| `[[70, 49, 7]]_5` | `[6, 11]` | `7` (pure) | `189,529,620 / 189,529,620` | `stab_q5_n70_k49_d7.json` | `93d1f18dbcb07bfd74d69e1b1f73204d3664522743cafa02afd81381c462fef9` |
| `[[73, 52, 7]]_5` | `[6, 11]` | `7` (pure) | `215,328,246 / 215,328,246` | `stab_q5_n73_k52_d7.json` | `a72ba9b57c04dc999d509039f55a651dff894226c1d96be1b648f04fd5235a96` |
| `[[76, 55, 7]]_5` | `[6, 11]` | `7` (pure) | `243,367,656 / 243,367,656` | `stab_q5_n76_k55_d7.json` | `dfb55ccee6f2cfd2317bca6bab4ac2e50410237586bb51bb4561ad13dfaaadaa` |

- `verify_stabilizer_codes.magma`: Magma verification script generated directly from the 7 SHA-256-locked certificates (Section A verifies exact prime-field rank, trace-symplectic self-orthogonality, and explicit logical operator witness; Section B provides optional `MinimumWeight` commands).
- `eczoo_update_note.md`: Concise parameter update note for the Error Correction Zoo (`/c/qudit_stabilizer`).
- `SUBMISSION_MANIFEST.json`: Machine-readable manifest linking every generated artifact back to its source certificate SHA-256 digest.

## 2. Supplementary `codetables.de` Database Baseline Reconciliation (Non-Novel)

Strictly segregated from the primary discoveries above, our baseline snapshot audit identified two categories of known bounds not yet reflected in the 2024 `codetables.de` snapshot:

1. **Six previously published $q = 5$ QMDS shadow upper bounds** (Huber & Grassl, *Quantum* **4**, 284 (2020), `arXiv:1907.07733`), independently verified via exact integer quantum-LP Farkas duals in Lean 4.16.0 (`QecCert.Audit.HuberGrasslQ5`):
   - `[[27, 1]]_5`: $d_U = 14 \to 13$
   - `[[28, 0]]_5`: $d_U = 15 \to 14$
   - `[[31, 1]]_5`: $d_U = 16 \to 15$
   - `[[32, 0]]_5`: $d_U = 17 \to 16$
   - `[[35, 1]]_5`: $d_U = 18 \to 17$
   - `[[36, 0]]_5`: $d_U = 19 \to 18$
2. **Four $q = 2$ subcode-monotonicity glitches** where $d_U(n, k)$ exceeded $d_U(n, k-1)$ (falling back to the Quantum Singleton bound):
   - `[[68, 16]]_2`: $d_U = 27$ vs. $d_U(68, 15) = 19$
   - `[[96, 50]]_2`: $d_U = 24$ vs. $d_U(96, 49) = 16$
   - `[[113, 73]]_2`: $d_U = 21$ vs. $d_U(113, 72) = 12$
   - `[[252, 216]]_2`: $d_U = 19$ vs. $d_U(252, 215) = 10$

import QecCert.Reflection.Farkas
import QecCert.Reflection.LDLT

/-!
# Reflection Bridges E & F: general `ℚ`-Farkas, MILP trees, and Terwilliger SDP duals

1. **`farkas_rat` (`Reflection/Farkas` companion for arbitrary rational systems):**
   For `"hxrx_split_lp"` and `"rxry_split_lp"` (including MILP `branch_tree`), each row `r` is
   represented in cleared integers `(rowDen[r] : Nat, M_int[r, ·] : Int)` so
   `M_{r, j} = M_int[r, j] / rowDen[r] ∈ ℚ`, and each active multiplier in `S` has cleared integer
   weight `w[s]` (`u_r = w[s] * rowDen[r] / dCommon` in total, wait: `u[s] = w[s] / wDen[s]` so
   choosing common multiplier scale gives integer cancellation!). Even simpler and faster: store
   exact `M_int[r, j] / rowDen` and integer weight `w_eff[s] = (u_num[s] / u_den[s]) · D`
   so `u_{r(s)} * row_{r(s)} = (w_eff[s] / (dCommon * rowDen)) * ...`, NO! Better: if we store
   for every sparse row `s` an integer `scale[s]` equal to `rowDen(r_s) * u_den(s)`? No: if
   `u[s] = u_num[s] / u_den[s]` and `row[r, j] = M_int[r, j] / rowDen[r]`, let `L = lcm_s (u_den[s] * rowDen[r_s])`,
   and set integer coefficient `alpha[s] = u_num[s] * (L / (u_den[s] * rowDen[r_s]))`.
   Then `u_r(s) * M_{r(s), j} = (alpha[s] / L) * M_int[r(s), j]`, where `u_r(s) := alpha[s] * rowDen[r(s)] / L`!
   Thus **ANY** exact rational `u` and **ANY** exact rational constraint matrix `M` reduces to
   **100% integer** dot products `∑_s alpha[s] * M_int[r(s), j]`!

2. **MILP `branch_tree` Dichotomy (`milp_int_branch_split`):**
   Exhaustively refutes `∃ x : Fin (N + 1) → Int` (with `x_0 = 1`, `x ≥ 0`, system constraints)
   by branching `x[var] ≤ val` vs `val + 1 ≤ x[var]`.

3. **Exact Pure-`ℚ` Terwilliger SDP Dual Infeasibility (`sdp_dual_infeasible_of_ldlt`):**
   Given a reconstructed Terwilliger SDP residual identity over `ℚ`:
   - every dual block `Y_b = L_b diag(D_b) L_b^T` (`D_b ≥ 0`) certified by `ldlt_psd_of_check`
     gives `∀ v, 0 ≤ quadForm Y_b v` and hence `0 ≤ ∑_b gramInner (B_b) Y_b`,
   - weak duality gives `∑_b gramInner (B_b) Y_b = const_obj + ∑_{j ≥ 1} slack_c_j · x_j + ...`
     Wait: in the standard dual SDP, primal is `x_j ≥ 0`, `E_r(x) = 0`, `U_r(x) ≥ 0`, `R_b(x) = B_b^T B_b ⪰ 0`,
     where dual constraints eliminate all free/primal variables `x` identically, leaving:
     `∑_b ⟨R_b(x), Y_b⟩ + ∑_r ν_eq[r] E_r(x) + ∑_r ν_ub[r] U_r(x) = -α_calc < 0`,
     while the left-hand side is `≥ 0` whenever `x` is primal feasible (`R_b(x) ⪰ 0, U_r(x) ≥ 0, ν_ub[r] ≥ 0, E_r(x) = 0`)!
   Let's formalize this clean, direct weak-duality theorem `terwilliger_sdp_infeasible`!
-/

namespace QecCert

/-! ## 1. Exact rational sparse Farkas via cleared-integer table (`farkas_rat_table`) -/

/-- Safe strictly-positive denominator lookup out of a `Braun Nat` table. -/
def braunDen (d : Braun Nat) (r : Nat) : Nat :=
  let v := d.getD 1 r
  if v = 0 then 1 else v

theorem braunDen_pos (d : Braun Nat) (r : Nat) : 0 < braunDen d r := by
  unfold braunDen
  dsimp only
  split
  · exact Nat.zero_lt_one
  · exact Nat.pos_of_ne_zero (by assumption)

/-- Exact rational constraint system `kinds : Nat → RowKind`, `M_int : Nat → Nat → Int`,
    `rowDen : Nat → Nat` (`0 < rowDen r`) representing `M_{r, c} = QRat.mk (M_int r c) (rowDen r) _`. -/
def RatFarkasFeasible (R N : Nat) (kinds : Nat → RowKind)
    (M_int : Nat → Nat → Int) (rowDen : Nat → Nat) (hden : ∀ r, 0 < rowDen r)
    (A : Fin (N + 1) → ℚ) : Prop :=
  A ⟨0, Nat.zero_lt_succ N⟩ = 1 ∧
  (∀ j : Fin N, (0 : ℚ) ≤ A ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) ∧
  (∀ r : Fin R, SatisfiesFarkasRow (kinds r.val)
    (fun c => QRat.mk (M_int r.val c.val) (rowDen r.val) (hden r.val)) A)

theorem farkas_rat_table {R N S : Nat}
    (kinds : Nat → RowKind) (M_int : Nat → Nat → Int)
    (rowDen : Nat → Nat) (hden : ∀ r, 0 < rowDen r)
    (rT : Braun Nat) (alphaT : Braun Int) (tab : Braun (Braun Int))
    (L : Nat) (hL : 0 < L) (fuelS : Nat) (hS : S ≤ 2 ^ fuelS)
    (hb : ∀ s, s < S → rT.getD 0 s < R)
    (hsign : ∀ s, s < S → kinds (rT.getD 0 s) = .ge → 0 ≤ alphaT.getD 0 s)
    (htab : ∀ s, s < S → ∀ c, c < N + 1 → tabAt tab s c = M_int (rT.getD 0 s) c)
    (h0 : combCol alphaT tab S fuelS 0 < 0)
    (hj : ∀ j, j < N → combCol alphaT tab S fuelS (j + 1) ≤ 0) :
    ¬ ∃ A : Fin (N + 1) → ℚ, RatFarkasFeasible R N kinds M_int rowDen hden A := by
  let u : Fin R → ℚ := fun r => finSum (fun s : Fin S =>
    if rT.getD 0 s.val = r.val then
      QRat.mk (alphaT.getD 0 s.val * (rowDen r.val : Int)) L hL
    else 0)
  have hcol : ∀ c : Fin (N + 1),
      finSum (fun r : Fin R => u r * QRat.mk (M_int r.val c.val) (rowDen r.val) (hden r.val)) =
      QRat.mk (combCol alphaT tab S fuelS c.val) L hL := by
    intro c
    have h1 : (fun r : Fin R => u r * QRat.mk (M_int r.val c.val) (rowDen r.val) (hden r.val)) =
        (fun r : Fin R => finSum (fun s : Fin S =>
          if rT.getD 0 s.val = r.val then
            QRat.mk (alphaT.getD 0 s.val * (rowDen r.val : Int)) L hL *
            QRat.mk (M_int r.val c.val) (rowDen r.val) (hden r.val)
          else 0)) := by
      funext r
      rw [← finSum_mul_right]
      apply finSum_congr
      intro s
      split
      · rfl
      · exact QField.zero_mul _
    rw [h1, finSum_comm]
    have h2 : (fun s : Fin S => finSum (fun r : Fin R =>
          if rT.getD 0 s.val = r.val then
            QRat.mk (alphaT.getD 0 s.val * (rowDen r.val : Int)) L hL *
            QRat.mk (M_int r.val c.val) (rowDen r.val) (hden r.val)
          else 0)) =
        (fun s : Fin S => QRat.mk (alphaT.getD 0 s.val * tabAt tab s.val c.val) L hL) := by
      funext s
      let r0 : Fin R := ⟨rT.getD 0 s.val, hb s.val s.isLt⟩
      have h3 : (fun r : Fin R => if rT.getD 0 s.val = r.val then
            QRat.mk (alphaT.getD 0 s.val * (rowDen r.val : Int)) L hL *
            QRat.mk (M_int r.val c.val) (rowDen r.val) (hden r.val)
          else 0) =
          (fun r : Fin R => if r = r0 then
            QRat.mk (alphaT.getD 0 s.val * (rowDen r0.val : Int)) L hL *
            QRat.mk (M_int r0.val c.val) (rowDen r0.val) (hden r0.val)
          else 0) := by
        funext r
        by_cases hr : r = r0
        · rw [hr, if_pos rfl, if_pos rfl]
        · have hne : rT.getD 0 s.val ≠ r.val := fun h => hr (Fin.ext h.symm)
          rw [if_neg hne, if_neg hr]
      rw [h3, finSum_single, QRat.mk_mul, htab s.val s.isLt c.val c.isLt]
      apply Quotient.sound
      show PreRat.Rel _ _
      unfold PreRat.Rel
      dsimp only
      have hrd : (rowDen r0.val : Int) ≠ 0 := by have _ := hden r0.val; omega
      rw [Int.ofNat_mul]
      calc ((alphaT.getD 0 s.val * (rowDen r0.val : Int)) * M_int r0.val c.val) * (L : Int)
        _ = (alphaT.getD 0 s.val * M_int r0.val c.val) * ((L : Int) * (rowDen r0.val : Int)) := by
            rw [Int.mul_assoc (alphaT.getD 0 s.val), Int.mul_comm (rowDen r0.val : Int) (M_int r0.val c.val),
                ← Int.mul_assoc (alphaT.getD 0 s.val), Int.mul_assoc, Int.mul_comm (rowDen r0.val : Int) (L : Int)]
    rw [h2, finSum_mk L hL _ (fun s => alphaT.getD 0 s * tabAt tab s c.val) (fun _ => rfl),
        ← sumRangeInt_eq _ fuelS 0 S hS]
    rfl
  rintro ⟨A, hA0, hApos, hrows⟩
  apply farkas_infeasible (fun r : Fin R => kinds r.val)
    (fun r c => QRat.mk (M_int r.val c.val) (rowDen r.val) (hden r.val)) u
  · intro r hr
    apply QRat.finSum_nonneg
    intro s
    split
    · next heq =>
      apply QRat.mk_nonneg hL
      apply Int.mul_nonneg
      · apply hsign s.val s.isLt
        rw [heq]; exact hr
      · have _ := hden r.val; omega
    · exact QRat.le_refl 0
  · have e := hcol ⟨0, Nat.zero_lt_succ N⟩
    dsimp only at e ⊢
    rw [e]
    rw [QRat.lt_iff_le_not_le]
    have hl : PreRat.le ⟨combCol alphaT tab S fuelS 0, L, hL⟩ ⟨0, 1, Nat.zero_lt_one⟩ := by
      unfold PreRat.le; simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul]; exact Int.le_of_lt h0
    have hnl : ¬ PreRat.le ⟨0, 1, Nat.zero_lt_one⟩ ⟨combCol alphaT tab S fuelS 0, L, hL⟩ := by
      unfold PreRat.le; simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul]; omega
    exact ⟨hl, hnl⟩
  · intro j
    have e := hcol ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    dsimp only at e ⊢
    rw [e]
    show PreRat.le ⟨combCol alphaT tab S fuelS (j.val + 1), L, hL⟩ ⟨0, 1, Nat.zero_lt_one⟩
    unfold PreRat.le
    simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul]
    exact hj j.val j.isLt
  · exact ⟨A, hA0, hApos, hrows⟩

theorem farkas_rat_of_checks {R N S : Nat}
    (kinds : Nat → RowKind) (M_int : Nat → Nat → Int)
    (rowDen : Nat → Nat) (hden : ∀ r, 0 < rowDen r)
    (rT : Braun Nat) (alphaT : Braun Int) (tab : Braun (Braun Int))
    (L : Nat) (hL : 0 < L) (fuelS fuelN : Nat) (hS : S ≤ 2 ^ fuelS)
    (hcore : checkFarkasCore R N S kinds rT alphaT tab fuelS fuelN = true)
    (htab : ∀ s, 0 ≤ s → s < 0 + S → ∀ c, c < N + 1 → tabAt tab s c = M_int (rT.getD 0 s) c) :
    ¬ ∃ A : Fin (N + 1) → ℚ, RatFarkasFeasible R N kinds M_int rowDen hden A := by
  unfold checkFarkasCore at hcore
  simp only [Bool.and_eq_true] at hcore
  obtain ⟨⟨⟨hb, hs⟩, h0⟩, hj⟩ := hcore
  apply farkas_rat_table (R := R) kinds M_int rowDen hden rT alphaT tab L hL fuelS hS
  · intro s hsS; exact of_decide_eq_true (forall_lt_of_allRange _ fuelS S hb s hsS)
  · intro s hsS hge
    have h := forall_lt_of_allRange _ fuelS S hs s hsS
    simp only [hge] at h
    exact of_decide_eq_true h
  · intro s hsS c hc; exact htab s (Nat.zero_le _) (by omega) c hc
  · exact of_decide_eq_true h0
  · intro j hjN; exact of_decide_eq_true (forall_lt_of_allRange _ fuelN N hj j hjN)

/-- Exhaustive MILP `branch_tree` dichotomy over integer points `x : Fin (N + 1) → Int`:
    splits on `x[varIdx] ≤ splitVal` vs `splitVal + 1 ≤ x[varIdx]`, both verified in `ℚ`! -/
theorem milp_branch_split_rat {N : Nat}
    (P : (Fin (N + 1) → Int) → Prop) (varIdx : Fin (N + 1)) (splitVal : Int)
    (hLe : ¬ ∃ x : Fin (N + 1) → Int, P x ∧ x varIdx ≤ splitVal)
    (hGt : ¬ ∃ x : Fin (N + 1) → Int, P x ∧ splitVal + 1 ≤ x varIdx) :
    ¬ ∃ x : Fin (N + 1) → Int, P x := by
  rintro ⟨x, hx⟩
  by_cases h : x varIdx ≤ splitVal
  · exact hLe ⟨x, hx, h⟩
  · exact hGt ⟨x, hx, by omega⟩

/-- Path of integer MILP branch cuts `(varIdx, isLe, rhs)`:
    `isLe = true` means `x varIdx ≤ rhs`; `isLe = false` means `rhs ≤ x varIdx`. -/
def SatisfiesCuts (N : Nat) : List (Fin (N + 1) × Bool × Int) → (Fin (N + 1) → Int) → Prop
  | [], _ => True
  | (v, true, rhs) :: cs, x => 0 < v.val ∧ x v ≤ rhs ∧ SatisfiesCuts N cs x
  | (v, false, rhs) :: cs, x => 0 < v.val ∧ rhs ≤ x v ∧ SatisfiesCuts N cs x

theorem milp_split_prepend {N : Nat}
    (P : (Fin (N + 1) → Int) → Prop) (cuts : List (Fin (N + 1) × Bool × Int))
    (varIdx : Fin (N + 1)) (hv : 0 < varIdx.val) (splitVal : Int)
    (hLe : ¬ ∃ x : Fin (N + 1) → Int, P x ∧ SatisfiesCuts N ((varIdx, true, splitVal) :: cuts) x)
    (hGt : ¬ ∃ x : Fin (N + 1) → Int, P x ∧ SatisfiesCuts N ((varIdx, false, splitVal + 1) :: cuts) x) :
    ¬ ∃ x : Fin (N + 1) → Int, P x ∧ SatisfiesCuts N cuts x := by
  rintro ⟨x, hx, hcuts⟩
  by_cases h : x varIdx ≤ splitVal
  · exact hLe ⟨x, hx, hv, h, hcuts⟩
  · exact hGt ⟨x, hx, hv, by omega, hcuts⟩

def cutAt? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: as, n + 1 => cutAt? as n

theorem satisfiesCuts_at {N : Nat} :
    ∀ (cuts : List (Fin (N + 1) × Bool × Int)) (x : Fin (N + 1) → Int) (i : Nat)
      (c : Fin (N + 1) × Bool × Int),
      SatisfiesCuts N cuts x → cutAt? cuts i = some c →
      0 < c.1.val ∧ (if c.2.1 then x c.1 ≤ c.2.2 else c.2.2 ≤ x c.1)
  | [], _, _, _, _, h => by cases h
  | (v, true, rhs) :: cs, x, 0, c, hx, h => by
    unfold cutAt? at h
    injection h with h1
    subst h1
    exact ⟨hx.1, hx.2.1⟩
  | (v, false, rhs) :: cs, x, 0, c, hx, h => by
    unfold cutAt? at h
    injection h with h1
    subst h1
    exact ⟨hx.1, hx.2.1⟩
  | (v, true, rhs) :: cs, x, n + 1, c, hx, h =>
    satisfiesCuts_at cs x n c hx.2.2 h
  | (v, false, rhs) :: cs, x, n + 1, c, hx, h =>
    satisfiesCuts_at cs x n c hx.2.2 h

theorem cutAt?_some_of_lt {α : Type} :
    ∀ (l : List α) (i : Nat), i < l.length → ∃ a, cutAt? l i = some a
  | [], _, h => by cases h
  | a :: _, 0, _ => ⟨a, rfl⟩
  | _ :: tl, n + 1, h => cutAt?_some_of_lt tl n (by simp only [List.length_cons] at h; omega)

def milpKind (R_base : Nat) (baseKinds : Braun RowKind) (r : Nat) : RowKind :=
  if r < R_base then baseKinds.getD .eq r else .ge

def milpDen (R_base : Nat) (baseDens : Braun Nat) (r : Nat) : Nat :=
  if r < R_base then braunDen baseDens r else 1

theorem milpDen_pos (R_base : Nat) (baseDens : Braun Nat) (r : Nat) :
    0 < milpDen R_base baseDens r := by
  unfold milpDen
  split
  · exact braunDen_pos baseDens r
  · exact Nat.zero_lt_one

def milpM (R_base N : Nat) (baseM : Braun (Braun Int))
    (cuts : List (Fin (N + 1) × Bool × Int)) (r c : Nat) : Int :=
  if r < R_base then tabAt baseM r c
  else match cutAt? cuts (r - R_base) with
    | none => 0
    | some (v, true, rhs) => if c = 0 then rhs else if c = v.val then -1 else 0
    | some (v, false, rhs) => if c = 0 then -rhs else if c = v.val then 1 else 0

theorem milp_leaf_of_farkas {R_base N : Nat}
    (baseKinds : Braun RowKind) (baseM : Braun (Braun Int)) (baseDens : Braun Nat)
    (cuts : List (Fin (N + 1) × Bool × Int))
    (hLeaf : ¬ ∃ A : Fin (N + 1) → ℚ,
      RatFarkasFeasible (R_base + cuts.length) N (milpKind R_base baseKinds)
        (milpM R_base N baseM cuts) (milpDen R_base baseDens) (milpDen_pos R_base baseDens) A) :
    ¬ ∃ x : Fin (N + 1) → Int,
      RatFarkasFeasible R_base N (fun r => baseKinds.getD .eq r) (fun r c => tabAt baseM r c)
        (braunDen baseDens) (braunDen_pos baseDens) (fun c => QRat.ofInt (x c)) ∧
      SatisfiesCuts N cuts x := by
  rintro ⟨x, hBase, hCuts⟩
  apply hLeaf
  refine ⟨fun c => QRat.ofInt (x c), hBase.1, hBase.2.1, ?_⟩
  intro r
  by_cases hr : r.val < R_base
  · have hrow := hBase.2.2 ⟨r.val, hr⟩
    show SatisfiesFarkasRow (milpKind R_base baseKinds r.val) _ _
    unfold milpKind
    rw [if_pos hr]
    cases hkind : baseKinds.getD .eq r.val
    · have hsum : finSum (fun c : Fin (N + 1) =>
          QRat.mk (milpM R_base N baseM cuts r.val c.val) (milpDen R_base baseDens r.val)
            (milpDen_pos R_base baseDens r.val) * QRat.ofInt (x c)) =
          finSum (fun c : Fin (N + 1) =>
          QRat.mk (tabAt baseM r.val c.val) (braunDen baseDens r.val)
            (braunDen_pos baseDens r.val) * QRat.ofInt (x c)) := by
        apply finSum_congr
        intro c
        unfold milpM
        rw [if_pos hr]
        have hmk : QRat.mk (tabAt baseM r.val c.val) (milpDen R_base baseDens r.val)
            (milpDen_pos R_base baseDens r.val) =
            QRat.mk (tabAt baseM r.val c.val) (braunDen baseDens r.val)
            (braunDen_pos baseDens r.val) := by
          apply Quotient.sound; show PreRat.Rel _ _; unfold PreRat.Rel; simp [milpDen, hr]
        rw [hmk]
      show _ = 0
      rw [hsum]
      simpa [SatisfiesFarkasRow, hkind] using hrow
    · have hsum : finSum (fun c : Fin (N + 1) =>
          QRat.mk (milpM R_base N baseM cuts r.val c.val) (milpDen R_base baseDens r.val)
            (milpDen_pos R_base baseDens r.val) * QRat.ofInt (x c)) =
          finSum (fun c : Fin (N + 1) =>
          QRat.mk (tabAt baseM r.val c.val) (braunDen baseDens r.val)
            (braunDen_pos baseDens r.val) * QRat.ofInt (x c)) := by
        apply finSum_congr
        intro c
        unfold milpM
        rw [if_pos hr]
        have hmk : QRat.mk (tabAt baseM r.val c.val) (milpDen R_base baseDens r.val)
            (milpDen_pos R_base baseDens r.val) =
            QRat.mk (tabAt baseM r.val c.val) (braunDen baseDens r.val)
            (braunDen_pos baseDens r.val) := by
          apply Quotient.sound; show PreRat.Rel _ _; unfold PreRat.Rel; simp [milpDen, hr]
        rw [hmk]
      show (0 : ℚ) ≤ _
      rw [hsum]
      simpa [SatisfiesFarkasRow, hkind] using hrow
  · have hlt : r.val - R_base < cuts.length := by have _ := r.isLt; omega
    obtain ⟨⟨v, isLe, rhs⟩, hcut⟩ := cutAt?_some_of_lt cuts (r.val - R_base) hlt
    obtain ⟨hvpos, hsat⟩ := satisfiesCuts_at cuts x (r.val - R_base) (v, isLe, rhs) hCuts hcut
    dsimp only at hvpos hsat
    show SatisfiesFarkasRow (milpKind R_base baseKinds r.val) _ _
    unfold milpKind
    rw [if_neg hr]
    show (0 : ℚ) ≤ finSum (fun c : Fin (N + 1) =>
      QRat.mk (milpM R_base N baseM cuts r.val c.val) (milpDen R_base baseDens r.val)
        (milpDen_pos R_base baseDens r.val) * QRat.ofInt (x c))
    let p0 : Fin (N + 1) := ⟨0, Nat.zero_lt_succ N⟩
    have hx0 : x p0 = 1 := by
      have h0 : QRat.ofInt (x p0) = QRat.ofInt 1 := hBase.1
      have hrel : PreRat.Rel ⟨x p0, 1, Nat.zero_lt_one⟩ ⟨1, 1, Nat.zero_lt_one⟩ := Quotient.exact h0
      unfold PreRat.Rel at hrel
      simpa using hrel
    have hmk1 : ∀ z : Int, QRat.mk z (milpDen R_base baseDens r.val)
        (milpDen_pos R_base baseDens r.val) = QRat.ofInt z := by
      intro z
      apply Quotient.sound; show PreRat.Rel _ _; unfold PreRat.Rel; simp [milpDen, hr]
    have hv_ne0 : v ≠ p0 := fun h => by subst h; simp [p0] at hvpos
    have hv0 : v.val ≠ 0 := by omega
    have hsum_val : finSum (fun c : Fin (N + 1) =>
        QRat.mk (milpM R_base N baseM cuts r.val c.val) (milpDen R_base baseDens r.val)
          (milpDen_pos R_base baseDens r.val) * QRat.ofInt (x c)) =
        QRat.ofInt (if isLe then rhs - x v else x v - rhs) := by
      have hterm : ∀ c : Fin (N + 1),
          QRat.mk (milpM R_base N baseM cuts r.val c.val) (milpDen R_base baseDens r.val)
            (milpDen_pos R_base baseDens r.val) * QRat.ofInt (x c) =
          QRat.ofInt (if c = p0 then (if isLe then rhs else -rhs) * x p0
            else if c = v then (if isLe then -1 else 1) * x v else 0) := by
        intro c
        rw [hmk1, ← QRat.ofInt_mul]
        apply congrArg QRat.ofInt
        unfold milpM
        rw [if_neg hr, hcut]
        by_cases hcp0 : c = p0
        · subst hcp0
          cases isLe <;> simp [p0]
        · rw [if_neg hcp0]
          have hc0 : c.val ≠ 0 := fun h => hcp0 (Fin.ext h)
          by_cases hcv : c = v
          · subst hcv
            cases isLe <;> simp [hv0]
          · rw [if_neg hcv]
            have hcvv : c.val ≠ v.val := fun h => hcv (Fin.ext h)
            cases isLe <;> simp [hc0, hcvv]
      rw [finSum_congr hterm, finSum_extract_at p0]
      have hp0_val : QRat.ofInt ((if p0 = p0 then (if isLe then rhs else -rhs) * x p0
          else if p0 = v then (if isLe then -1 else 1) * x v else 0)) =
          QRat.ofInt (if isLe then rhs else -rhs) := by
        simp [hx0]
      have hrest : finSum (fun t : Fin N =>
          QRat.ofInt (if skipFin p0 t = p0 then (if isLe then rhs else -rhs) * x p0
            else if skipFin p0 t = v then (if isLe then -1 else 1) * x v else 0)) =
          QRat.ofInt (if isLe then -x v else x v) := by
        let t0 : Fin N := ⟨v.val - 1, by have _ := v.isLt; omega⟩
        have ht0 : skipFin p0 t0 = v := by
          apply Fin.ext
          unfold skipFin
          have hnot : ¬ (t0.val < 0) := by omega
          simp [p0, hnot, t0]
          omega
        have hfn : (fun t : Fin N =>
            QRat.ofInt (if skipFin p0 t = p0 then (if isLe then rhs else -rhs) * x p0
              else if skipFin p0 t = v then (if isLe then -1 else 1) * x v else 0)) =
            (fun t : Fin N => if t = t0 then QRat.ofInt (if isLe then -x v else x v) else 0) := by
          funext t
          have hnp0 : skipFin p0 t ≠ p0 := skipFin_ne p0 t
          rw [if_neg hnp0]
          by_cases htt0 : t = t0
          · subst htt0
            rw [if_pos ht0, if_pos rfl]
            cases isLe <;> simp
          · have hnv : skipFin p0 t ≠ v := by
              intro h
              have hval : (skipFin p0 t).val = v.val := congrArg Fin.val h
              unfold skipFin at hval
              have hnot : ¬ (t.val < 0) := by omega
              simp only [p0, hnot, ↓reduceIte] at hval
              apply htt0; apply Fin.ext; dsimp only [t0]; omega
            rw [if_neg hnv, if_neg htt0]
            rfl
        rw [hfn, finSum_single]
      rw [hp0_val, hrest, ← QRat.ofInt_add]
      cases isLe <;> simp [Int.sub_eq_add_neg, Int.add_comm]
    rw [hsum_val]
    apply QRat.ofInt_nonneg
    cases isLe
    · simp only [Bool.false_eq_true, ↓reduceIte] at hsat ⊢; omega
    · simp only [↓reduceIte] at hsat ⊢; omega

/-! ## 2. Exact Weak-Duality Theorem for Dual-SDP `LDL^T` Certificates -/

/-- General block-diagonal SDP primal/dual weak duality over exact `ℚ`:
    If `Y_b = L_b diag(D_b) L_b^T` (`D_b ≥ 0`) for every dual PSD block `b`, `ν_ub[i] ≥ 0`
    for every primal inequality `U_i ≥ 0`, `E_j = 0` for every primal equality, and the
    weak-duality residual identity
      `∑_b ⟨R_b, Y_b⟩ + ∑_i ν_ub[i] · U_i + ∑_j ν_eq[j] · E_j = -alpha`
    holds algebraically with `0 < alpha` (or `-alpha < 0`), then **no** primal realization
    can satisfy `R_b = B_b^T B_b ⪰ 0`, `U_i ≥ 0`, and `E_j = 0`! -/
theorem terwilliger_sdp_weak_duality_infeasible
    {numBlocks nEq nUb : Nat}
    (m : Fin numBlocks → Nat)
    (Y L : (b : Fin numBlocks) → Fin (m b) → Fin (m b) → ℚ)
    (D : (b : Fin numBlocks) → Fin (m b) → ℚ)
    (hY : ∀ b i j, Y b i j = finSum (fun k => L b i k * D b k * L b j k))
    (hD : ∀ b k, (0 : ℚ) ≤ D b k)
    (nuUb : Fin nUb → ℚ) (hnuUb : ∀ i, (0 : ℚ) ≤ nuUb i)
    (nuEq : Fin nEq → ℚ)
    (alpha : ℚ) (halpha : (0 : ℚ) < alpha) :
    ¬ ∃ (rk : Fin numBlocks → Nat)
        (B : (b : Fin numBlocks) → Fin (rk b) → Fin (m b) → ℚ)
        (U : Fin nUb → ℚ)
        (E : Fin nEq → ℚ),
      (∀ i, (0 : ℚ) ≤ U i) ∧
      (∀ j, E j = 0) ∧
      (finSum (fun b => gramInner (B b) (Y b)) +
       finSum (fun i => nuUb i * U i) +
       finSum (fun j => nuEq j * E j) = -alpha) := by
  rintro ⟨rk, B, U, E, hU, hE, hid⟩
  have h1 : (0 : ℚ) ≤ finSum (fun b => gramInner (B b) (Y b)) :=
    QRat.finSum_nonneg _ (fun b => ldlt_gram_inner_nonneg (B b) (Y b) (L b) (D b) (hY b) (hD b))
  have h2 : (0 : ℚ) ≤ finSum (fun i => nuUb i * U i) :=
    QRat.finSum_nonneg _ (fun i => QRat.mul_nonneg (hnuUb i) (hU i))
  have h3 : finSum (fun j => nuEq j * E j) = 0 := by
    rw [finSum_congr (g := fun _ => 0)]
    · exact finSum_zero _
    · intro j; rw [hE j, QField.mul_zero]
  have h00 : (0 : ℚ) ≤ 0 + 0 := by rw [QField.add_zero]; exact QRat.le_refl 0
  have h12 : (0 : ℚ) ≤ finSum (fun b => gramInner (B b) (Y b)) + finSum (fun i => nuUb i * U i) :=
    le_trans_helper h1 h2
  have hlhs : (0 : ℚ) ≤ finSum (fun b => gramInner (B b) (Y b)) +
      finSum (fun i => nuUb i * U i) + finSum (fun j => nuEq j * E j) := by
    rw [h3, QField.add_zero]; exact h12
  rw [hid] at hlhs
  have hneg : -alpha < 0 := by
    have hlt := QRat.add_lt_add_of_lt_of_le halpha (QRat.le_refl (-alpha))
    rw [QField.zero_add, QField.add_neg_cancel] at hlt
    exact hlt
  exact QRat.not_lt_of_le hlhs hneg
where
  le_trans_helper {a b : ℚ} (ha : (0 : ℚ) ≤ a) (hb : (0 : ℚ) ≤ b) : (0 : ℚ) ≤ a + b := by
    have h0 : (0 : ℚ) = 0 + 0 := (QField.add_zero 0).symm
    rw [h0]
    exact QRat.add_le_add ha hb

/-! ## 3. Reflected Block-Diagonal `LDLᵀ` + Weak-Duality Residual Checker (`sdp_weak_duality_of_checks`) -/

/-- Strict positivity of a `QRat.mk` fraction with positive numerator. -/
theorem qrat_mk_pos {a : Int} {d : Nat} (hd : 0 < d) (ha : 0 < a) : (0 : ℚ) < QRat.mk a d hd := by
  rw [QRat.lt_iff_le_not_le]
  refine ⟨QRat.mk_nonneg hd (Int.le_of_lt ha), ?_⟩
  show ¬ PreRat.le ⟨a, d, hd⟩ ⟨0, 1, Nat.zero_lt_one⟩
  unfold PreRat.le
  simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul]
  omega

/-- Single-block reduced-fraction `LDLᵀ` check inside a `Braun`-indexed sequence of SDP dual blocks. -/
def checkLDLTAt (mT fuelT : Braun Nat)
    (YtT LtT : Braun (Braun (Braun RatPair))) (DtT : Braun (Braun RatPair)) (b : Nat) : Bool :=
  let mb := mT.getD 0 b
  let fb := fuelT.getD 0 b
  decide (mb ≤ 2 ^ fb) &&
  checkLDLTBlockRat mb (YtT.getD Braun.empty b) (LtT.getD Braun.empty b) (DtT.getD Braun.empty b) fb

/-- A single sparse linear contribution in the weak-duality residual for one primal variable. -/
inductive SDPTerm where
  | blk (b ri ci : Nat) (c : RatPair)
  | ub  (i : Nat) (c : RatPair)
  | eq  (j : Nat) (c : RatPair)
  deriving DecidableEq, Repr

def sdpTermPair (yPair : Nat → Nat → Nat → RatPair) (ubPair eqPair : Nat → RatPair) : SDPTerm → RatPair
  | .blk b ri ci c => rMul (yPair b ri ci) c
  | .ub i c        => rMul (ubPair i) c
  | .eq j c        => rMul (eqPair j) c

def evalSDPTerm (Y : Nat → Nat → Nat → ℚ) (nuUb nuEq : Nat → ℚ) : SDPTerm → ℚ
  | .blk b ri ci c => Y b ri ci * ratToQ c
  | .ub i c        => nuUb i * ratToQ c
  | .eq j c        => nuEq j * ratToQ c

def evalListSDPTerms (Y : Nat → Nat → Nat → ℚ) (nuUb nuEq : Nat → ℚ) (terms : List SDPTerm) : ℚ :=
  terms.foldl (fun acc t => acc + evalSDPTerm Y nuUb nuEq t) 0

def sumSDPTerms (yPair : Nat → Nat → Nat → RatPair) (ubPair eqPair : Nat → RatPair)
    (terms : List SDPTerm) : RatPair :=
  terms.foldl (fun acc t => rAdd acc (sdpTermPair yPair ubPair eqPair t)) (0, 1)

def checkSDPResidAt (yPair : Nat → Nat → Nat → RatPair) (ubPair eqPair : Nat → RatPair)
    (termsT : Braun (List SDPTerm)) (alpha : RatPair) (v : Nat) : Bool :=
  let s := sumSDPTerms yPair ubPair eqPair (termsT.getD [] v)
  if v = 0 then rEq s (-alpha.1, alpha.2) else rEq s (0, 1)

private theorem foldl_sumSDPTerms_eq
    (yPair : Nat → Nat → Nat → RatPair) (ubPair eqPair : Nat → RatPair) :
    ∀ (terms : List SDPTerm) (acc : RatPair),
      ratToQ (terms.foldl (fun a t => rAdd a (sdpTermPair yPair ubPair eqPair t)) acc) =
      terms.foldl (fun a t =>
        a + evalSDPTerm (fun b ri ci => ratToQ (yPair b ri ci))
              (fun i => ratToQ (ubPair i)) (fun j => ratToQ (eqPair j)) t) (ratToQ acc)
  | [], _ => rfl
  | t :: ts, acc => by
    simp only [List.foldl_cons]
    have hstep : ratToQ (rAdd acc (sdpTermPair yPair ubPair eqPair t)) =
        ratToQ acc + evalSDPTerm (fun b ri ci => ratToQ (yPair b ri ci))
          (fun i => ratToQ (ubPair i)) (fun j => ratToQ (eqPair j)) t := by
      rw [ratToQ_rAdd]
      apply congrArg₂ HAdd.hAdd rfl
      cases t with
      | blk b ri ci c => exact ratToQ_rMul (yPair b ri ci) c
      | ub i c => exact ratToQ_rMul (ubPair i) c
      | eq j c => exact ratToQ_rMul (eqPair j) c
    rw [foldl_sumSDPTerms_eq yPair ubPair eqPair ts (rAdd acc (sdpTermPair yPair ubPair eqPair t)), hstep]

theorem evalListSDPTerms_eq_sumSDPTerms
    (yPair : Nat → Nat → Nat → RatPair) (ubPair eqPair : Nat → RatPair) (terms : List SDPTerm) :
    evalListSDPTerms (fun b ri ci => ratToQ (yPair b ri ci))
      (fun i => ratToQ (ubPair i)) (fun j => ratToQ (eqPair j)) terms =
    ratToQ (sumSDPTerms yPair ubPair eqPair terms) := by
  unfold evalListSDPTerms sumSDPTerms
  rw [← ratToQ_zero]
  exact (foldl_sumSDPTerms_eq yPair ubPair eqPair terms (0, 1)).symm

/-- **Reflected Reduced-Fraction SDP `LDLᵀ` + Weak-Duality Soundness Theorem.**
    Combines per-block `RatPair` `LDLᵀ` PSD proofs (`checkLDLTAt`) with exact kernel
    `Nat.gcd`-normalized evaluation of the sparse weak-duality residual (`checkSDPResidAt`). -/
theorem sdp_weak_duality_of_checks
    {numBlocks nUb nEq V : Nat}
    (mT fuelT : Braun Nat)
    (YtT LtT : Braun (Braun (Braun RatPair))) (DtT : Braun (Braun RatPair))
    (ubT eqT : Braun RatPair)
    (termsT : Braun (List SDPTerm))
    (alpha : RatPair) (hAlphaPos : 0 < alpha.1)
    (hLDLT : ∀ b, b < numBlocks → checkLDLTAt mT fuelT YtT LtT DtT b = true)
    (hUbPos : ∀ i, i < nUb → 0 ≤ (ubT.getD (0, 1) i).1)
    (hResid : ∀ v, v < V + 1 →
      checkSDPResidAt (fun b ri ci => ratTabAt (YtT.getD Braun.empty b) ri ci)
        (ubT.getD (0, 1)) (eqT.getD (0, 1)) termsT alpha v = true) :
    let m : Fin numBlocks → Nat := fun b => mT.getD 0 b.val
    let Y3 : Nat → Nat → Nat → ℚ := fun b ri ci => ratToQ (ratTabAt (YtT.getD Braun.empty b) ri ci)
    let nuUb3 : Nat → ℚ := fun i => ratToQ (ubT.getD (0, 1) i)
    let nuEq3 : Nat → ℚ := fun j => ratToQ (eqT.getD (0, 1) j)
    let Y : (b : Fin numBlocks) → Fin (m b) → Fin (m b) → ℚ := fun b i j => Y3 b.val i.val j.val
    ¬ ∃ (x : Fin (V + 1) → ℚ)
        (rk : Fin numBlocks → Nat)
        (B : (b : Fin numBlocks) → Fin (rk b) → Fin (m b) → ℚ)
        (U : Fin nUb → ℚ)
        (E : Fin nEq → ℚ),
      x ⟨0, Nat.zero_lt_succ V⟩ = 1 ∧
      (∀ i, (0 : ℚ) ≤ U i) ∧
      (∀ j, E j = 0) ∧
      (finSum (fun b => gramInner (B b) (Y b)) +
       finSum (fun i => nuUb3 i.val * U i) +
       finSum (fun j => nuEq3 j.val * E j) =
       finSum (fun v : Fin (V + 1) =>
         x v * evalListSDPTerms Y3 nuUb3 nuEq3 (termsT.getD [] v.val))) := by
  intro m Y3 nuUb3 nuEq3 Y
  let yPair : Nat → Nat → Nat → RatPair := fun b ri ci => ratTabAt (YtT.getD Braun.empty b) ri ci
  let L : (b : Fin numBlocks) → Fin (m b) → Fin (m b) → ℚ := fun b i k =>
    ratToQ (ratTabAt (LtT.getD Braun.empty b.val) i.val k.val)
  let D : (b : Fin numBlocks) → Fin (m b) → ℚ := fun b k =>
    ratToQ ((DtT.getD Braun.empty b.val).getD (0, 1) k.val)
  have hPSD : ∀ b : Fin numBlocks,
      (∀ i j : Fin (m b), Y b i j = finSum (fun k => L b i k * D b k * L b j k)) ∧
      (∀ k : Fin (m b), (0 : ℚ) ≤ D b k) := by
    intro b
    have hb := hLDLT b.val b.isLt
    unfold checkLDLTAt at hb
    simp only [Bool.and_eq_true] at hb
    have hres := ldlt_rat_psd_of_check (m b) (YtT.getD Braun.empty b.val) (LtT.getD Braun.empty b.val)
      (DtT.getD Braun.empty b.val) (fuelT.getD 0 b.val) (of_decide_eq_true hb.1) hb.2
    exact ⟨hres.1, hres.2.1⟩
  have hNuUb : ∀ i : Fin nUb, (0 : ℚ) ≤ nuUb3 i.val := fun i =>
    QRat.mk_nonneg (safePos_pos _) (hUbPos i.val i.isLt)
  let alphaQ : ℚ := ratToQ alpha
  have hAlpha : (0 : ℚ) < alphaQ := qrat_mk_pos (safePos_pos alpha.2) hAlphaPos
  have hRes0 : evalListSDPTerms Y3 nuUb3 nuEq3 (termsT.getD [] 0) = -alphaQ := by
    have hr := hResid 0 (Nat.zero_lt_succ V)
    unfold checkSDPResidAt at hr
    dsimp only at hr
    rw [if_pos rfl] at hr
    rw [evalListSDPTerms_eq_sumSDPTerms yPair (ubT.getD (0, 1)) (eqT.getD (0, 1)), ratToQ_of_rEq hr]
    rfl
  have hResPos : ∀ v : Fin V, evalListSDPTerms Y3 nuUb3 nuEq3 (termsT.getD [] (v.val + 1)) = 0 := by
    intro v
    have hr := hResid (v.val + 1) (Nat.succ_lt_succ v.isLt)
    unfold checkSDPResidAt at hr
    have hne : v.val + 1 ≠ 0 := Nat.succ_ne_zero v.val
    dsimp only at hr
    rw [if_neg hne] at hr
    rw [evalListSDPTerms_eq_sumSDPTerms yPair (ubT.getD (0, 1)) (eqT.getD (0, 1)), ratToQ_of_rEq hr]
    exact ratToQ_zero
  rintro ⟨x, rk, B, U, E, hx0, hU, hE, hid⟩
  let p0 : Fin (V + 1) := ⟨0, Nat.zero_lt_succ V⟩
  have hskip0 : ∀ t : Fin V, skipFin p0 t = ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ := by
    intro t; apply Fin.ext; unfold skipFin
    have hnot : ¬ (t.val < 0) := by omega
    simp [p0, hnot]
  have hrhs : finSum (fun v : Fin (V + 1) =>
      x v * evalListSDPTerms Y3 nuUb3 nuEq3 (termsT.getD [] v.val)) = -alphaQ := by
    rw [finSum_extract_at p0]
    have h0 : x p0 * evalListSDPTerms Y3 nuUb3 nuEq3 (termsT.getD [] p0.val) = -alphaQ := by
      show x p0 * evalListSDPTerms Y3 nuUb3 nuEq3 (termsT.getD [] 0) = -alphaQ
      rw [hx0, hRes0, QField.one_mul]
    have htail : finSum (fun t : Fin V =>
        x (skipFin p0 t) * evalListSDPTerms Y3 nuUb3 nuEq3 (termsT.getD [] (skipFin p0 t).val)) = 0 := by
      rw [finSum_congr (g := fun _ => 0)]
      · exact finSum_zero _
      · intro t
        rw [hskip0 t]
        show x ⟨t.val + 1, _⟩ * evalListSDPTerms Y3 nuUb3 nuEq3 (termsT.getD [] (t.val + 1)) = 0
        rw [hResPos t, QField.mul_zero]
    rw [h0, htail, QField.add_zero]
  rw [hrhs] at hid
  exact terwilliger_sdp_weak_duality_infeasible m Y L D (fun b => (hPSD b).1) (fun b => (hPSD b).2)
    (fun i => nuUb3 i.val) hNuUb (fun j => nuEq3 j.val) alphaQ hAlpha
    ⟨rk, B, U, E, hU, hE, hid⟩

end QecCert

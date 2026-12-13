import QecCert.Reflection.Core

/-!
# Reflection Bridge A: exact integer Farkas certificates and the quantum LP

1. `farkas_int_table`: a sparse integer Farkas certificate `(rowIdx, w)` for an integer system
   `M_r · [1, A] (= / ≥) 0` refutes every rational `A` with `A_0 = 1`, `A_{j ≥ 1} ≥ 0`.
   The certificate check is phrased against a *row table* (the certificate's own copy of the rows
   it uses); `htab` ties each table row to the true system row `M (rowIdx s)`, and is itself
   discharged by kernel evaluation of `M`.
2. A Lean-native definition of the quantum linear-programming system for an `[[n, k, d]]_q`
   stabilizer code (`QuantumLPFeasible`): normalization, MacWilliams identities and the
   Rains / Huber–Grassl qudit shadow inequalities, with Krawtchouk polynomials and shadow
   coefficients defined from Pascal binomials (`binom`) and evaluated through `binomFast`,
   which is *proven* equal to `binom`.
-/

namespace QecCert

/-! ## 1. Integer Farkas certificates against a row table -/

/-- Table entry lookup. -/
def tabAt (tab : Braun (Braun Int)) (s c : Nat) : Int := (tab.getD .empty s).getD 0 c

/-- Integer dual combination of column `c` over the `S` certificate rows. -/
def combCol (wT : Braun Int) (tab : Braun (Braun Int)) (S fuelS c : Nat) : Int :=
  sumRangeInt (fun s => wT.getD 0 s * tabAt tab s c) fuelS 0 S

theorem farkas_int_table {R N S : Nat}
    (kinds : Nat → RowKind) (M : Nat → Nat → Int)
    (rT : Braun Nat) (wT : Braun Int) (tab : Braun (Braun Int))
    (fuelS : Nat) (hS : S ≤ 2 ^ fuelS)
    (hb : ∀ s, s < S → rT.getD 0 s < R)
    (hsign : ∀ s, s < S → kinds (rT.getD 0 s) = .ge → 0 ≤ wT.getD 0 s)
    (htab : ∀ s, s < S → ∀ c, c < N + 1 → tabAt tab s c = M (rT.getD 0 s) c)
    (h0 : combCol wT tab S fuelS 0 < 0)
    (hj : ∀ j, j < N → combCol wT tab S fuelS (j + 1) ≤ 0) :
    ¬ ∃ A : Fin (N + 1) → ℚ, A ⟨0, Nat.zero_lt_succ N⟩ = 1 ∧
      (∀ j : Fin N, (0 : ℚ) ≤ A ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) ∧
      (∀ r : Fin R, SatisfiesFarkasRow (kinds r.val) (fun c => QRat.ofInt (M r.val c.val)) A) := by
  let u : Fin R → ℚ := fun r => finSum (fun s : Fin S =>
    if rT.getD 0 s.val = r.val then QRat.ofInt (wT.getD 0 s.val) else 0)
  have hcol : ∀ c : Fin (N + 1),
      finSum (fun r : Fin R => u r * QRat.ofInt (M r.val c.val)) =
      QRat.ofInt (combCol wT tab S fuelS c.val) := by
    intro c
    have h1 : (fun r : Fin R => u r * QRat.ofInt (M r.val c.val)) =
        (fun r : Fin R => finSum (fun s : Fin S =>
          if rT.getD 0 s.val = r.val then
            QRat.ofInt (wT.getD 0 s.val) * QRat.ofInt (M r.val c.val) else 0)) := by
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
            QRat.ofInt (wT.getD 0 s.val) * QRat.ofInt (M r.val c.val) else 0)) =
        (fun s : Fin S => QRat.ofInt (wT.getD 0 s.val * tabAt tab s.val c.val)) := by
      funext s
      let r0 : Fin R := ⟨rT.getD 0 s.val, hb s.val s.isLt⟩
      have h3 : (fun r : Fin R => if rT.getD 0 s.val = r.val then
            QRat.ofInt (wT.getD 0 s.val) * QRat.ofInt (M r.val c.val) else 0) =
          (fun r : Fin R => if r = r0 then
            QRat.ofInt (wT.getD 0 s.val) * QRat.ofInt (M r0.val c.val) else 0) := by
        funext r
        by_cases hr : r = r0
        · rw [hr, if_pos rfl, if_pos rfl]
        · have hne : rT.getD 0 s.val ≠ r.val := fun h => hr (Fin.ext h.symm)
          rw [if_neg hne, if_neg hr]
      rw [h3, finSum_single, ← QRat.ofInt_mul, htab s.val s.isLt c.val c.isLt]
    rw [h2, finSum_ofInt _ (fun s => wT.getD 0 s * tabAt tab s c.val) (fun _ => rfl),
        ← sumRangeInt_eq _ fuelS 0 S hS]
    rfl
  apply farkas_infeasible (fun r : Fin R => kinds r.val) (fun r c => QRat.ofInt (M r.val c.val)) u
  · intro r hr
    apply QRat.finSum_nonneg
    intro s
    split
    · next heq =>
      apply QRat.ofInt_nonneg
      apply hsign s.val s.isLt
      rw [heq]; exact hr
    · exact QRat.le_refl 0
  · have e := hcol ⟨0, Nat.zero_lt_succ N⟩
    dsimp only at e ⊢
    rw [e]
    exact QRat.ofInt_neg_lt h0
  · intro j
    have e := hcol ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    dsimp only at e ⊢
    rw [e]
    exact QRat.ofInt_nonpos (hj j.val j.isLt)

/-- Cheap executable part of a Farkas certificate check (row bounds, multiplier signs, combination). -/
def checkFarkasCore (R N S : Nat) (kinds : Nat → RowKind)
    (rT : Braun Nat) (wT : Braun Int) (tab : Braun (Braun Int)) (fuelS fuelN : Nat) : Bool :=
  allRange (fun s => decide (rT.getD 0 s < R)) fuelS 0 S &&
  allRange (fun s => match kinds (rT.getD 0 s) with
    | .eq => true
    | .ge => decide (0 ≤ wT.getD 0 s)) fuelS 0 S &&
  decide (combCol wT tab S fuelS 0 < 0) &&
  allRange (fun j => decide (combCol wT tab S fuelS (j + 1) ≤ 0)) fuelN 0 N

/-- Table-correctness check for certificate rows `[sLo, sLo + sLen)`. -/
def checkTableRows (M : Nat → Nat → Int) (N : Nat) (rT : Braun Nat) (tab : Braun (Braun Int))
    (fuelN fuelS sLo sLen : Nat) : Bool :=
  allRange (fun s => allRange (fun c => decide (tabAt tab s c = M (rT.getD 0 s) c)) fuelN 0 (N + 1))
    fuelS sLo sLen

theorem of_checkTableRows (M : Nat → Nat → Int) (N : Nat) (rT : Braun Nat) (tab : Braun (Braun Int))
    (fuelN fuelS sLo sLen : Nat) (h : checkTableRows M N rT tab fuelN fuelS sLo sLen = true) :
    ∀ s, sLo ≤ s → s < sLo + sLen → ∀ c, c < N + 1 → tabAt tab s c = M (rT.getD 0 s) c := by
  intro s hlo hhi c hc
  have hs := of_allRange _ fuelS sLo sLen h s hlo hhi
  exact of_decide_eq_true (of_allRange _ fuelN 0 (N + 1) hs c (Nat.zero_le _) (by omega))

theorem farkas_int_of_checks {R N S : Nat}
    (kinds : Nat → RowKind) (M : Nat → Nat → Int)
    (rT : Braun Nat) (wT : Braun Int) (tab : Braun (Braun Int))
    (fuelS fuelN : Nat) (hS : S ≤ 2 ^ fuelS)
    (hcore : checkFarkasCore R N S kinds rT wT tab fuelS fuelN = true)
    (htab : ∀ s, 0 ≤ s → s < 0 + S → ∀ c, c < N + 1 → tabAt tab s c = M (rT.getD 0 s) c) :
    ¬ ∃ A : Fin (N + 1) → ℚ, A ⟨0, Nat.zero_lt_succ N⟩ = 1 ∧
      (∀ j : Fin N, (0 : ℚ) ≤ A ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) ∧
      (∀ r : Fin R, SatisfiesFarkasRow (kinds r.val) (fun c => QRat.ofInt (M r.val c.val)) A) := by
  unfold checkFarkasCore at hcore
  simp only [Bool.and_eq_true] at hcore
  obtain ⟨⟨⟨hb, hs⟩, h0⟩, hj⟩ := hcore
  apply farkas_int_table kinds M rT wT tab fuelS hS
  · intro s hsS
    exact of_decide_eq_true (forall_lt_of_allRange _ fuelS S hb s hsS)
  · intro s hsS hge
    have h := forall_lt_of_allRange _ fuelS S hs s hsS
    simp only [hge] at h
    exact of_decide_eq_true h
  · intro s hsS c hc
    exact htab s (Nat.zero_le _) (by omega) c hc
  · exact of_decide_eq_true h0
  · intro j hjN
    exact of_decide_eq_true (forall_lt_of_allRange _ fuelN N hj j hjN)

/-! ## 2. Binomial coefficients: fast evaluation proven equal to Pascal's rule -/

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by cases n <;> rfl

theorem binom_eq_zero_of_lt : ∀ {n k : Nat}, n < k → binom n k = 0
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    show binom n k + binom n (k + 1) = 0
    rw [binom_eq_zero_of_lt (by omega : n < k), binom_eq_zero_of_lt (by omega : n < k + 1)]

/-- `C(n, k+1) · (k+1) = C(n, k) · (n - k)`. -/
theorem binom_succ_mul : ∀ (n k : Nat), binom n (k + 1) * (k + 1) = binom n k * (n - k)
  | 0, k => by
    show 0 * (k + 1) = binom 0 k * (0 - k)
    simp
  | n + 1, 0 => by
    have ih := binom_succ_mul n 0
    rw [binom_zero_right, Nat.sub_zero, Nat.one_mul, Nat.mul_one] at ih
    show (binom n 0 + binom n (0 + 1)) * (0 + 1) = binom (n + 1) 0 * (n + 1 - 0)
    rw [binom_zero_right, binom_zero_right, ih]
    omega
  | n + 1, k + 1 => by
    have ih1 := binom_succ_mul n k
    have ih2 := binom_succ_mul n (k + 1)
    show (binom n (k + 1) + binom n (k + 1 + 1)) * (k + 1 + 1) =
         (binom n k + binom n (k + 1)) * (n + 1 - (k + 1))
    have hsub : n + 1 - (k + 1) = n - k := by omega
    rw [hsub, Nat.add_mul, ih2, Nat.add_mul, ← ih1]
    by_cases hk : k < n
    · rw [← Nat.mul_add, ← Nat.mul_add]
      congr 1
      omega
    · rw [binom_eq_zero_of_lt (by omega : n < k + 1)]
      simp

/-- Fast multiplicative binomial `C(n, k+1) = C(n, k) (n - k) / (k + 1)` (exact division). -/
def binomFast (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => binomFast n k * (n - k) / (k + 1)

theorem binomFast_eq (n : Nat) : ∀ k, binomFast n k = binom n k
  | 0 => (binom_zero_right n).symm
  | k + 1 => by
    rw [binomFast, binomFast_eq n k, ← binom_succ_mul, Nat.mul_div_cancel _ (Nat.succ_pos k)]

theorem binomFast_eq_binom : binomFast = binom :=
  funext fun n => funext fun k => binomFast_eq n k

/-! ## 3. The quantum LP of an `[[n, k, d]]_q` code -/

/-- `∑_{t < m} f t` (short linear recursion, `m ≤ n + 1` here). -/
def sumUpTo (f : Nat → Int) : Nat → Int
  | 0 => 0
  | m + 1 => sumUpTo f m + f m

/-- Krawtchouk polynomial `K_j^{(Q)}(i; n) = ∑_{r=0}^{j} (-1)^r (Q-1)^{j-r} C(i, r) C(n-i, j-r)`
    for a pluggable binomial function `bin` (instantiated with `binom` in statements and with the
    provably equal `binomFast` for evaluation). -/
def krawWith (bin : Nat → Nat → Nat) (Q n j i : Nat) : Int :=
  sumUpTo (fun r => intPow (-1) r * intPow ((Q : Int) - 1) (j - r) *
    (bin i r : Int) * (bin (n - i) (j - r) : Int)) (j + 1)

/-- Qudit shadow coefficient: the coefficient of `y^j` in `((q-1) + (q+1) y)^(n-i) (y - 1)^i`, i.e.
    `S(x, y) = ∑_i A_i ((q-1)x + (q+1)y)^(n-i) (y-x)^i` (Rains 1999; Huber–Grassl 2020; up to the
    positive factor `q^{-(n-k)}`), whose coefficients are nonnegative for every quantum code. -/
def shadowWith (bin : Nat → Nat → Nat) (q n j i : Nat) : Int :=
  sumUpTo (fun b => (bin (n - i) (j - b) : Int) * intPow ((q : Int) - 1) (n - i - (j - b)) *
    intPow ((q : Int) + 1) (j - b) * (bin i b : Int) * intPow (-1) (i - b)) (j + 1)

/-- Row kinds of the quantum LP (`3n + 2` rows):
    * `r = 0`: normalization (`eq`);
    * `r = j ∈ [1, n]`: MacWilliams `q^{n-k} B_j - q^{n-k} A_j`, `eq` for `j < d` or `k = 0`, else `ge`;
    * `r = n + 1 + j`, `j ∈ [0, n]`: shadow coefficient `S_j ≥ 0`;
    * `r = 2n + 1 + i`, `i ∈ [1, n]`: purity `A_i = 0` (`eq`; the zero row unless forced). -/
def qlpKind (n k d : Nat) (r : Nat) : RowKind :=
  if r = 0 then .eq
  else if r ≤ n then (if r < d ∨ k = 0 then .eq else .ge)
  else if r ≤ 2 * n + 1 then .ge
  else .eq

/-- Normalization, MacWilliams and shadow rows (`r ≤ 2n + 1`); independent of `d`. -/
def qlpMainEntry (bin : Nat → Nat → Nat) (q n k : Nat) (r c : Nat) : Int :=
  if r = 0 then (if c = 0 then 1 - intPow (q : Int) (n - k) else 1)
  else if r ≤ n then krawWith bin (q * q) n r c - (if c = r then intPow (q : Int) (n - k) else 0)
  else shadowWith bin q n (r - (n + 1)) c

/-- Integer entries `M_{r, c}` of the quantum LP; column `c` multiplies `A_c` (`A_0 = 1`). -/
def qlpEntryWith (bin : Nat → Nat → Nat) (q n k d : Nat) (pure : Bool) (r c : Nat) : Int :=
  if r ≤ 2 * n + 1 then qlpMainEntry bin q n k r c
  else if (pure = true ∨ k = 0) ∧ r - (2 * n + 1) < d ∧ c = r - (2 * n + 1) then 1 else 0

/-- **The quantum LP of an `[[n, k, d]]_q` stabilizer code** (`A : Fin (n + 1) → ℚ` is the
    weight distribution of the stabilizer group, `B` that of its symplectic dual):
    `A_0 = 1`, `A_i ≥ 0`, `∑ A_i = q^{n-k}`, MacWilliams `q^{n-k} B_j = ∑_i K_j^{(q²)}(i) A_i` with
    `B_j = A_j` (`j < d`), `B_j ≥ A_j` (`j ≥ d`), `B = A` when `k = 0`, shadow `S_j ≥ 0`, and purity
    `A_i = 0` for `1 ≤ i < d` when `pure` or `k = 0` (Grassl's convention for `k = 0`). Every
    `[[n, k, d]]_q` code (pure if `pure = true`) gives a feasible point (Shor–Laflamme, Rains,
    Ketkar–Klappenecker–Kumar–Sarvepalli, Huber–Grassl); infeasibility therefore refutes the code. -/
def QuantumLPFeasible (q n k d : Nat) (pure : Bool) (A : Fin (n + 1) → ℚ) : Prop :=
  A ⟨0, Nat.zero_lt_succ n⟩ = 1 ∧
  (∀ j : Fin n, (0 : ℚ) ≤ A ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) ∧
  (∀ r : Fin (3 * n + 2), SatisfiesFarkasRow (qlpKind n k d r.val)
    (fun c => QRat.ofInt (qlpEntryWith binom q n k d pure r.val c.val)) A)

/-! ### Monotonicity in `d`: refuting distance `d` refutes every distance `d' ≥ d` -/

theorem satisfiesRow_ge_of_eq {N : Nat} {row A : Fin (N + 1) → ℚ}
    (h : SatisfiesFarkasRow .eq row A) : SatisfiesFarkasRow .ge row A := by
  unfold SatisfiesFarkasRow at *
  rw [h]
  exact QRat.le_refl 0

theorem satisfiesRow_zero {N : Nat} (kind : RowKind) (A : Fin (N + 1) → ℚ) :
    SatisfiesFarkasRow kind (fun _ => QRat.ofInt 0) A := by
  have hs : finSum (fun j : Fin (N + 1) => QRat.ofInt 0 * A j) = 0 := by
    rw [finSum_congr (g := fun _ => 0)]
    · exact finSum_zero _
    · intro j
      rw [QRat.ofInt_zero]
      exact QField.zero_mul _
  cases kind
  · exact hs
  · show (0 : ℚ) ≤ _
    rw [hs]
    exact QRat.le_refl 0

theorem qlpKind_mono {n k d d' : Nat} (hdd : d ≤ d') (r : Nat) :
    qlpKind n k d' r = .ge → qlpKind n k d r = .ge := by
  unfold qlpKind
  by_cases h1 : r = 0
  · simp [h1]
  · by_cases h2 : r ≤ n
    · by_cases h3 : r < d' ∨ k = 0
      · simp [h1, h2, h3]
      · have h4 : ¬ (r < d ∨ k = 0) := by omega
        simp [h1, h2, h3, h4]
    · simp [h1, h2]

/-- The quantum LP for distance `d'` implies the one for any `d ≤ d'`. -/
theorem quantumLP_mono {q n k d d' : Nat} {pure : Bool} (hdd : d ≤ d') {A : Fin (n + 1) → ℚ}
    (h : QuantumLPFeasible q n k d' pure A) : QuantumLPFeasible q n k d pure A := by
  obtain ⟨h0, hpos, hrows⟩ := h
  refine ⟨h0, hpos, fun r => ?_⟩
  have hr := hrows r
  by_cases hlow : r.val ≤ 2 * n + 1
  · have hent : (fun c : Fin (n + 1) => QRat.ofInt (qlpEntryWith binom q n k d pure r.val c.val)) =
        (fun c : Fin (n + 1) => QRat.ofInt (qlpEntryWith binom q n k d' pure r.val c.val)) := by
      funext c
      simp only [qlpEntryWith, hlow, ↓reduceIte]
    rw [hent]
    cases hk' : qlpKind n k d' r.val with
    | eq =>
      rw [hk'] at hr
      cases hk : qlpKind n k d r.val with
      | eq => exact hr
      | ge => exact satisfiesRow_ge_of_eq hr
    | ge =>
      rw [hk'] at hr
      rw [qlpKind_mono hdd r.val hk']
      exact hr
  · have hkd : ∀ e, qlpKind n k e r.val = .eq := by
      intro e
      unfold qlpKind
      have hr0 : r.val ≠ 0 := by omega
      have hrn : ¬ r.val ≤ n := by omega
      simp [hr0, hrn, hlow]
    rw [hkd d]
    rw [hkd d'] at hr
    by_cases hF : (pure = true ∨ k = 0) ∧ r.val - (2 * n + 1) < d
    · have hent : (fun c : Fin (n + 1) => QRat.ofInt (qlpEntryWith binom q n k d pure r.val c.val)) =
          (fun c : Fin (n + 1) => QRat.ofInt (qlpEntryWith binom q n k d' pure r.val c.val)) := by
        funext c
        have hd' : r.val - (2 * n + 1) < d' := by omega
        simp only [qlpEntryWith, hlow, ↓reduceIte]
        by_cases hc : c.val = r.val - (2 * n + 1)
        · simp [hc, hF.1, hF.2, hd']
        · simp [hc]
      rw [hent]
      exact hr
    · have hent : (fun c : Fin (n + 1) => QRat.ofInt (qlpEntryWith binom q n k d pure r.val c.val)) =
          (fun _ : Fin (n + 1) => QRat.ofInt 0) := by
        funext c
        simp only [qlpEntryWith, hlow, ↓reduceIte]
        rw [if_neg]
        intro hc
        exact hF ⟨hc.1, hc.2.1⟩
      rw [hent]
      exact satisfiesRow_zero .eq A

/-- Master reflection theorem for quantum-LP Farkas certificates. -/
theorem quantumLP_infeasible_of_checks (q n k d S : Nat) (pure : Bool)
    (rT : Braun Nat) (wT : Braun Int) (tab : Braun (Braun Int))
    (fuelS fuelN : Nat) (hS : S ≤ 2 ^ fuelS)
    (hcore : checkFarkasCore (3 * n + 2) n S (qlpKind n k d) rT wT tab fuelS fuelN = true)
    (htab : ∀ s, 0 ≤ s → s < 0 + S → ∀ c, c < n + 1 →
      tabAt tab s c = qlpEntryWith binomFast q n k d pure (rT.getD 0 s) c) :
    ¬ ∃ A : Fin (n + 1) → ℚ, QuantumLPFeasible q n k d pure A := by
  rw [binomFast_eq_binom] at htab
  rintro ⟨A, hA0, hApos, hrows⟩
  exact farkas_int_of_checks (qlpKind n k d) (qlpEntryWith binom q n k d pure)
    rT wT tab fuelS fuelN hS hcore htab ⟨A, hA0, hApos, hrows⟩

end QecCert

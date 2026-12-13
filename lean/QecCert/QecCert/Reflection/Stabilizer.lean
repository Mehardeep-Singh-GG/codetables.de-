import QecCert.Reflection.Core

/-!
# Reflection Bridge C: finite-field stabilizer rank, isotropy and distance witnesses

Supports $q \in \{2, 3, 4, 5, 7, 8\}$ (including the degree-3 extension `F8 = F2[γ]/(γ³+γ+1)`
built here) and proves:

* `linearIndep_of_pivotInv`: exact rank $r$ (`LinearIndepSymp K H`) from a $K$-inverse `P_inv`
  of the $r \times r$ pivot submatrix $P_{i, b} = \mathrm{coords}(H_i)_{\mathrm{pivots}[b]}$,
* `not_stabSubspace_of_pivotInv`: exact $w \notin \mathrm{rowSpan}_K(H)$ from the unique candidate
  coefficients $c_j = \sum_b \mathrm{coords}(w)_{\mathrm{pivots}[b]} P^{-1}_{b, j}$ and a single
  witness coordinate `colDiff` where $w$ and $\sum c_j H_j$ differ,
* `isTraceIsotropic_of_upper`: checking $a < b \implies \langle H_a, H_b\rangle_{\mathrm{ts}} = 0$
  suffices for full trace-symplectic self-orthogonality `IsTraceIsotropic K H`,
* Fast `Braun`-backed executable checkers and soundness theorems `stabilizer_witness_of_checks`
  (for `k ≥ 1`) and `selfDual_stabilizer_witness_of_checks` (for `k = 0`).

Also exposes small-$n$ exhaustive distance / pure checks (`checkStabilizerPureDistance` /
`stabilizer_pure_of_check`) via a zero-overhead finite-field enumeration when `(2*q)^d` or
`|K|^r` is tiny (e.g. `[[5,1,3]]_2`, `[[9,1,3]]_2`, `[[4,0,3]]_3`).
-/

namespace QecCert

/-! ## 1. Octonary finite field `𝔽_8 = 𝔽_2[γ] / (γ³ + γ + 1)` -/

structure F8 where
  c0 : Fp 2
  c1 : Fp 2
  c2 : Fp 2
  deriving DecidableEq, Repr

namespace F8

def zero : F8 := ⟨0, 0, 0⟩
def one  : F8 := ⟨1, 0, 0⟩
def gamma : F8 := ⟨0, 1, 0⟩
def gammaSq : F8 := ⟨0, 0, 1⟩

instance : Zero F8 := ⟨zero⟩
instance : QOne F8 := ⟨one⟩
instance : OfNat F8 0 := ⟨zero⟩
instance : OfNat F8 1 := ⟨one⟩

instance : Add F8 where
  add a b := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩

instance : Neg F8 where
  neg a := a

instance : Sub F8 where
  sub a b := a + b

instance : Mul F8 where
  mul a b :=
    let d0 := a.c0 * b.c0
    let d1 := a.c0 * b.c1 + a.c1 * b.c0
    let d2 := a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0
    let d3 := a.c1 * b.c2 + a.c2 * b.c1
    let d4 := a.c2 * b.c2
    ⟨d0 + d3, d1 + d3 + d4, d2 + d4⟩

instance : QInv F8 where
  inv a :=
    let a2 := a * a
    let a4 := a2 * a2
    a4 * a2

/-- `Tr_{𝔽_8 / 𝔽_2}(c0 + c1 γ + c2 γ²) = c0` since `Tr(1) = 1`, `Tr(γ) = Tr(γ²) = 0`. -/
def trace (a : F8) : Fp 2 := a.c0

def smulF2 (s : Fp 2) (a : F8) : F8 := ⟨s * a.c0, s * a.c1, s * a.c2⟩

def ofCode : Fin 8 → F8
  | ⟨0, _⟩ => ⟨0, 0, 0⟩
  | ⟨1, _⟩ => ⟨1, 0, 0⟩
  | ⟨2, _⟩ => ⟨0, 1, 0⟩
  | ⟨3, _⟩ => ⟨1, 1, 0⟩
  | ⟨4, _⟩ => ⟨0, 0, 1⟩
  | ⟨5, _⟩ => ⟨1, 0, 1⟩
  | ⟨6, _⟩ => ⟨0, 1, 1⟩
  | ⟨7, _⟩ => ⟨1, 1, 1⟩

def toCode (a : F8) : Fin 8 :=
  ⟨a.c0.val + 2 * a.c1.val + 4 * a.c2.val, by
    have h0 := a.c0.isLt; have h1 := a.c1.isLt; have h2 := a.c2.isLt; omega⟩

theorem ofCode_toCode (a : F8) : ofCode (toCode a) = a := by
  rcases a with ⟨⟨v0, h0⟩, ⟨v1, h1⟩, ⟨v2, h2⟩⟩
  match v0, v1, v2 with
  | 0, 0, 0 => rfl | 1, 0, 0 => rfl | 0, 1, 0 => rfl | 1, 1, 0 => rfl
  | 0, 0, 1 => rfl | 1, 0, 1 => rfl | 0, 1, 1 => rfl | 1, 1, 1 => rfl
  | v0 + 2, _, _ => omega | _, v1 + 2, _ => omega | _, _, v2 + 2 => omega

instance instDecidableForallF8 (P : F8 → Prop) [∀ x, Decidable (P x)] :
    Decidable (∀ x : F8, P x) :=
  match decForallFin 8 (fun i => P (ofCode i)) with
  | isTrue h => isTrue (fun x => by rw [← ofCode_toCode x]; exact h (toCode x))
  | isFalse h => isFalse (fun hall => h (fun i => hall (ofCode i)))

theorem gamma_minimal_poly : gamma * gamma * gamma + gamma + 1 = (0 : F8) := by decide

theorem trace_eq_frobenius (x : F8) :
    (⟨trace x, 0, 0⟩ : F8) = x + x * x + (x * x) * (x * x) := by
  revert x; decide

end F8

instance instQFieldF8 : QField F8 where
  decEq := inferInstance
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_zero := by decide
  neg_add_cancel := by decide
  sub_eq_add_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  mul_one := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide
  inv_zero := by decide

instance instTraceFieldF8 : TraceField (Fp 2) F8 where
  deg := 3
  deg_pos := by decide
  smulK := F8.smulF2
  trace := F8.trace
  basis
    | ⟨0, _⟩ => F8.one
    | ⟨1, _⟩ => F8.gamma
    | ⟨2, _⟩ => F8.gammaSq
  coords x
    | ⟨0, _⟩ => x.c0
    | ⟨1, _⟩ => x.c1
    | ⟨2, _⟩ => x.c2
  dualBasis
    | ⟨0, _⟩ => F8.one
    | ⟨1, _⟩ => F8.gammaSq
    | ⟨2, _⟩ => F8.gamma
  smul_add := by decide
  add_smul := by decide
  mul_smul := by decide
  one_smul := by decide
  zero_smul := by decide
  smul_zero := by decide
  smul_neg := by decide
  neg_smul := by decide
  smul_mul_left := by decide
  basis_sum := by decide
  coords_basis c j := by
    have h : ∀ c0 c1 c2 : Fp 2, ∀ j : Fin 3,
      (let f : Fin 3 → Fp 2 := fun i => match i with | ⟨0, _⟩ => c0 | ⟨1, _⟩ => c1 | ⟨2, _⟩ => c2
       let s := finSum (fun i : Fin 3 => F8.smulF2 (f i)
         (match i with | ⟨0, _⟩ => F8.one | ⟨1, _⟩ => F8.gamma | ⟨2, _⟩ => F8.gammaSq))
       (match j with | ⟨0, _⟩ => s.c0 | ⟨1, _⟩ => s.c1 | ⟨2, _⟩ => s.c2) = f j) := by decide
    have h1 := h (c ⟨0, by decide⟩) (c ⟨1, by decide⟩) (c ⟨2, by decide⟩) j
    simp only [finSum] at h1 ⊢
    rcases j with ⟨jv, hj⟩
    match jv with
    | 0 => exact h1
    | 1 => exact h1
    | 2 => exact h1
    | m + 3 => omega
  trace_add := by decide
  trace_neg := by decide
  trace_sub := by decide
  trace_smul := by decide
  trace_zero := by decide
  trace_dual := by decide

/-! ## 2. Exact rank, isotropy and non-membership via a pivot inverse -/

theorem linearIndep_of_pivotInv {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    {r n : Nat} (H : Fin r → SympVec F n)
    (pivots : Fin r → Fin (2 * tf.deg * n)) (P_inv : Fin r → Fin r → K)
    (hinv : ∀ i j : Fin r,
      finSum (fun b : Fin r => sympToCoords K (H i) (pivots b) * P_inv b j) =
      if i = j then 1 else 0) :
    LinearIndepSymp K H := by
  intro c hc j
  have hcol : ∀ b : Fin r, finSum (fun i : Fin r => c i * sympToCoords K (H i) (pivots b)) = 0 := by
    intro b
    rw [← sympToCoords_linComb, hc, sympToCoords_zero]
  have hzero : finSum (fun b : Fin r =>
      (finSum (fun i : Fin r => c i * sympToCoords K (H i) (pivots b))) * P_inv b j) = 0 := by
    rw [finSum_congr (g := fun _ => 0)]
    · exact finSum_zero r
    · intro b; rw [hcol b, QField.zero_mul]
  have hswap : finSum (fun b : Fin r =>
      (finSum (fun i : Fin r => c i * sympToCoords K (H i) (pivots b))) * P_inv b j) =
      finSum (fun i : Fin r =>
        c i * finSum (fun b : Fin r => sympToCoords K (H i) (pivots b) * P_inv b j)) := by
    have h1 : (fun b : Fin r =>
        (finSum (fun i : Fin r => c i * sympToCoords K (H i) (pivots b))) * P_inv b j) =
        (fun b : Fin r =>
          finSum (fun i : Fin r => c i * (sympToCoords K (H i) (pivots b) * P_inv b j))) := by
      funext b
      rw [← finSum_mul_right]
      exact finSum_congr (fun i => QField.mul_assoc (c i) _ _)
    rw [h1, finSum_comm]
    exact finSum_congr (fun i => finSum_mul_left (c i) _)
  rw [hswap] at hzero
  have hcollapse : finSum (fun i : Fin r =>
      c i * finSum (fun b : Fin r => sympToCoords K (H i) (pivots b) * P_inv b j)) =
      finSum (fun i : Fin r => if i = j then c j else 0) := by
    apply finSum_congr
    intro i
    rw [hinv i j]
    by_cases hij : i = j
    · subst hij; simp [QField.mul_one]
    · simp [hij, QField.mul_zero]
  rw [hcollapse, finSum_single] at hzero
  exact hzero

theorem not_stabSubspace_of_pivotInv {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    {r n : Nat} (H : Fin r → SympVec F n)
    (pivots : Fin r → Fin (2 * tf.deg * n)) (P_inv : Fin r → Fin r → K)
    (hinv : ∀ i j : Fin r,
      finSum (fun b : Fin r => sympToCoords K (H i) (pivots b) * P_inv b j) =
      if i = j then 1 else 0)
    (w : SympVec F n) (colDiff : Fin (2 * tf.deg * n))
    (hdiff : sympToCoords K w colDiff ≠
      finSum (fun j : Fin r =>
        (finSum (fun b : Fin r => sympToCoords K w (pivots b) * P_inv b j)) *
        sympToCoords K (H j) colDiff)) :
    ¬ stabSubspace K H w := by
  rintro ⟨c, hw⟩
  apply hdiff
  have hc_eq : ∀ j : Fin r,
      c j = finSum (fun b : Fin r => sympToCoords K w (pivots b) * P_inv b j) := by
    intro j
    have h1 : (fun b : Fin r => sympToCoords K w (pivots b) * P_inv b j) =
        (fun b : Fin r =>
          finSum (fun i : Fin r => c i * (sympToCoords K (H i) (pivots b) * P_inv b j))) := by
      funext b
      rw [hw, sympToCoords_linComb, ← finSum_mul_right]
      exact finSum_congr (fun i => QField.mul_assoc (c i) _ _)
    rw [finSum_congr (fun b => congrFun h1 b), finSum_comm]
    have h2 : finSum (fun i : Fin r =>
        finSum (fun b : Fin r => c i * (sympToCoords K (H i) (pivots b) * P_inv b j))) =
        finSum (fun i : Fin r => if i = j then c j else 0) := by
      apply finSum_congr
      intro i
      rw [finSum_mul_left, hinv i j]
      by_cases hij : i = j
      · subst hij; simp [QField.mul_one]
      · simp [hij, QField.mul_zero]
    rw [h2, finSum_single]
  conv => lhs; rw [hw, sympToCoords_linComb]
  exact finSum_congr (fun j => congrArg (fun s => s * sympToCoords K (H j) colDiff) (hc_eq j))

theorem isTraceIsotropic_of_upper {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    {r n : Nat} (H : Fin r → SympVec F n)
    (hupper : ∀ a b : Fin r, a.val < b.val → traceSympForm (K := K) (H a) (H b) = 0) :
    IsTraceIsotropic K H := by
  intro i j
  by_cases hlt : i.val < j.val
  · exact hupper i j hlt
  · by_cases heq : i.val = j.val
    · rw [Fin.ext heq]; exact traceSympForm_self (H j)
    · rw [traceSympForm_skew (H i) (H j), hupper j i (by omega), QField.neg_zero]

/-! ## 3. `O(log n)`-depth `Braun`-backed trace-symplectic & weight evaluators -/

def fastTraceSympForm (K : Type) {F : Type} [QField K] [QField F] [tf : TraceField K F]
    {n : Nat} (u v : SympVec F n) (fuelN : Nat) : K :=
  tf.trace (sumRangeField (fun i =>
    if h : i < n then u.x ⟨i, h⟩ * v.z ⟨i, h⟩ - u.z ⟨i, h⟩ * v.x ⟨i, h⟩ else 0) fuelN 0 n)

theorem fastTraceSympForm_eq {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    {n : Nat} (u v : SympVec F n) (fuelN : Nat) (hfuelN : n ≤ 2 ^ fuelN) :
    fastTraceSympForm K u v fuelN = traceSympForm (K := K) u v := by
  unfold fastTraceSympForm traceSympForm sympForm
  congr 1
  exact (finSum_eq_sumRangeField
    (fun i : Fin n => u.x i * v.z i - u.z i * v.x i)
    (fun i => if h : i < n then u.x ⟨i, h⟩ * v.z ⟨i, h⟩ - u.z ⟨i, h⟩ * v.x ⟨i, h⟩ else 0)
    fuelN hfuelN (fun i => by simp [i.isLt])).symm

def fastSympWeight {F : Type} [QField F] {n : Nat} (u : SympVec F n) (fuelN : Nat) : Nat :=
  sumRangeNat (fun i => if h : i < n then coordWeight (u.x ⟨i, h⟩) (u.z ⟨i, h⟩) else 0) fuelN 0 n

theorem sympWeight_eq_linSumNat {F : Type} [QField F] :
    {n : Nat} → (u : SympVec F n) → (g : Nat → Nat) →
    (∀ i : Fin n, coordWeight (u.x i) (u.z i) = g i.val) → sympWeight u = linSumNat g 0 n
  | 0, _, _, _ => rfl
  | n + 1, u, g, hg => by
    let u' : SympVec F n :=
      ⟨fun i => u.x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, fun i => u.z ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩⟩
    have ih := sympWeight_eq_linSumNat u' g (fun i => hg ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    simp only [sympWeight, linSumNat, Nat.zero_add]
    rw [ih, hg ⟨n, Nat.lt_succ_self n⟩]

theorem fastSympWeight_eq {F : Type} [QField F] {n : Nat} (u : SympVec F n)
    (fuelN : Nat) (hfuelN : n ≤ 2 ^ fuelN) :
    fastSympWeight u fuelN = sympWeight u := by
  unfold fastSympWeight
  rw [sumRangeNat_eq _ fuelN 0 n hfuelN,
      sympWeight_eq_linSumNat u (fun i => if h : i < n then coordWeight (u.x ⟨i, h⟩) (u.z ⟨i, h⟩) else 0)
        (fun i => by simp [i.isLt])]

def sympVecOfBraun {F : Type} [QField F] (n : Nat) (xT zT : Braun F) : SympVec F n :=
  ⟨fun i => xT.getD 0 i.val, fun i => zT.getD 0 i.val⟩

/-! ## 4. Partitionable executable stabilizer checkers (arbitrary `r`, `n`) -/

/-- Check `(P · P_inv)_{i, j} = δ_{i, j}` on rows `[iLo, iLo + iLen)`. -/
def checkPivotInvRows (K : Type) {F : Type} [QField K] [QField F] [tf : TraceField K F]
    {r n : Nat} (H : Fin r → SympVec F n)
    (pivots : Fin r → Fin (2 * tf.deg * n)) (P_inv : Fin r → Fin r → K)
    (fuelR iLo iLen : Nat) : Bool :=
  allRange (fun i =>
    allRange (fun j =>
      if hi : i < r then if hj : j < r then
        let s := sumRangeField (fun b =>
          if hb : b < r then sympToCoords K (H ⟨i, hi⟩) (pivots ⟨b, hb⟩) * P_inv ⟨b, hb⟩ ⟨j, hj⟩ else 0)
          fuelR 0 r
        decide (s = if (⟨i, hi⟩ : Fin r) = ⟨j, hj⟩ then 1 else 0)
      else true else true) fuelR 0 r) fuelR iLo iLen

theorem of_checkPivotInvRows {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    {r n : Nat} (H : Fin r → SympVec F n)
    (pivots : Fin r → Fin (2 * tf.deg * n)) (P_inv : Fin r → Fin r → K)
    (fuelR iLo iLen : Nat) (hfuelR : r ≤ 2 ^ fuelR)
    (h : checkPivotInvRows K H pivots P_inv fuelR iLo iLen = true) :
    ∀ i, iLo ≤ i → i < iLo + iLen → ∀ (hi : i < r) (j : Fin r),
      finSum (fun b : Fin r => sympToCoords K (H ⟨i, hi⟩) (pivots b) * P_inv b j) =
      if (⟨i, hi⟩ : Fin r) = j then 1 else 0 := by
  intro i hlo hhi hi j
  have hiRow := of_allRange _ fuelR iLo iLen h i hlo hhi
  have hjEntry := of_allRange _ fuelR 0 r hiRow j.val (Nat.zero_le _) (by have _ := j.isLt; omega)
  simp only [hi, j.isLt, ↓reduceDIte] at hjEntry
  rw [finSum_eq_sumRangeField
    (fun b : Fin r => sympToCoords K (H ⟨i, hi⟩) (pivots b) * P_inv b j)
    (fun b => if hb : b < r then sympToCoords K (H ⟨i, hi⟩) (pivots ⟨b, hb⟩) * P_inv ⟨b, hb⟩ j else 0)
    fuelR hfuelR (fun b => by simp [b.isLt])]
  exact of_decide_eq_true hjEntry

/-- Check upper-triangular isotropy `⟨H_a, H_b⟩_ts = 0` for `a ∈ [aLo, aLo + aLen)`, `b > a`. -/
def checkIsoUpperRows (K : Type) {F : Type} [QField K] [QField F] [tf : TraceField K F]
    {r n : Nat} (H : Fin r → SympVec F n) (fuelR fuelN aLo aLen : Nat) : Bool :=
  allRange (fun a =>
    allRange (fun b =>
      if ha : a < r then if hb : b < r then
        decide (fastTraceSympForm K (H ⟨a, ha⟩) (H ⟨b, hb⟩) fuelN = 0)
      else true else true) fuelR (a + 1) (r - (a + 1))) fuelR aLo aLen

theorem of_checkIsoUpperRows {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    {r n : Nat} (H : Fin r → SympVec F n) (fuelR fuelN aLo aLen : Nat) (hfuelN : n ≤ 2 ^ fuelN)
    (h : checkIsoUpperRows K H fuelR fuelN aLo aLen = true) :
    ∀ a, aLo ≤ a → a < aLo + aLen → ∀ (ha : a < r) (b : Fin r), a < b.val →
      traceSympForm (K := K) (H ⟨a, ha⟩) (H b) = 0 := by
  intro a hlo hhi ha b hab
  have haRow := of_allRange _ fuelR aLo aLen h a hlo hhi
  have hbEntry := of_allRange _ fuelR (a + 1) (r - (a + 1)) haRow b.val (by omega) (by omega)
  simp only [ha, b.isLt, ↓reduceDIte] at hbEntry
  rw [← fastTraceSympForm_eq (H ⟨a, ha⟩) (H b) fuelN hfuelN]
  exact of_decide_eq_true hbEntry

/-- Check `⟨H_i, w⟩_ts = 0` for all `i < r`, `w ∉ C`, and `sympWeight w = d`. -/
def checkStabLogicalWitness (K : Type) {F : Type} [QField K] [QField F] [tf : TraceField K F]
    {r n : Nat} (H : Fin r → SympVec F n)
    (pivots : Fin r → Fin (2 * tf.deg * n)) (P_inv : Fin r → Fin r → K)
    (w : SympVec F n) (colDiff : Fin (2 * tf.deg * n)) (d fuelR fuelN : Nat) : Bool :=
  allRange (fun i =>
    if hi : i < r then decide (fastTraceSympForm K (H ⟨i, hi⟩) w fuelN = 0) else true) fuelR 0 r &&
  decide (sympToCoords K w colDiff ≠ sumRangeField (fun j =>
    if hj : j < r then
      sumRangeField (fun b =>
        if hb : b < r then sympToCoords K w (pivots ⟨b, hb⟩) * P_inv ⟨b, hb⟩ ⟨j, hj⟩ else 0) fuelR 0 r
      * sympToCoords K (H ⟨j, hj⟩) colDiff
    else 0) fuelR 0 r) &&
  decide (fastSympWeight w fuelN = d)

theorem stabilizer_witness_of_checks {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    {r n : Nat} (H : Fin r → SympVec F n)
    (pivots : Fin r → Fin (2 * tf.deg * n)) (P_inv : Fin r → Fin r → K)
    (w : SympVec F n) (colDiff : Fin (2 * tf.deg * n)) (d fuelR fuelN : Nat)
    (hfuelR : r ≤ 2 ^ fuelR) (hfuelN : n ≤ 2 ^ fuelN)
    (hpiv : ∀ i, 0 ≤ i → i < 0 + r → ∀ (hi : i < r) (j : Fin r),
      finSum (fun b : Fin r => sympToCoords K (H ⟨i, hi⟩) (pivots b) * P_inv b j) =
      if (⟨i, hi⟩ : Fin r) = j then 1 else 0)
    (hiso : ∀ a, 0 ≤ a → a < 0 + r → ∀ (ha : a < r) (b : Fin r), a < b.val →
      traceSympForm (K := K) (H ⟨a, ha⟩) (H b) = 0)
    (hwit : checkStabLogicalWitness K H pivots P_inv w colDiff d fuelR fuelN = true) :
    IsStabilizerGen K H ∧ stabDual K H w ∧ ¬ stabSubspace K H w ∧ sympWeight w = d := by
  have hinv : ∀ i j : Fin r,
      finSum (fun b : Fin r => sympToCoords K (H i) (pivots b) * P_inv b j) = if i = j then 1 else 0 :=
    fun i j => hpiv i.val (Nat.zero_le _) (by omega) i.isLt j
  have hiso' : IsTraceIsotropic K H :=
    isTraceIsotropic_of_upper H (fun a b hab => hiso a.val (Nat.zero_le _) (by omega) a.isLt b hab)
  unfold checkStabLogicalWitness at hwit
  simp only [Bool.and_eq_true] at hwit
  obtain ⟨⟨hdual, hdiff⟩, hwt⟩ := hwit
  refine ⟨⟨linearIndep_of_pivotInv H pivots P_inv hinv, hiso'⟩, ?_, ?_, ?_⟩
  · intro i
    have hi := forall_lt_of_allRange _ fuelR r hdual i.val i.isLt
    simp only [i.isLt, ↓reduceDIte] at hi
    rw [← fastTraceSympForm_eq (H i) w fuelN hfuelN]
    exact of_decide_eq_true hi
  · apply not_stabSubspace_of_pivotInv H pivots P_inv hinv w colDiff
    have hne := of_decide_eq_true hdiff
    intro heq
    apply hne
    rw [heq]
    refine finSum_eq_sumRangeField
      (fun j : Fin r =>
        (finSum (fun b : Fin r => sympToCoords K w (pivots b) * P_inv b j)) * sympToCoords K (H j) colDiff)
      _ fuelR hfuelR (fun j => ?_)
    simp only [j.isLt, ↓reduceDIte]
    congr 1
    exact finSum_eq_sumRangeField _ _ fuelR hfuelR (fun b => by simp [b.isLt])
  · rw [← fastSympWeight_eq w fuelN hfuelN]
    exact of_decide_eq_true hwt

/-- Check self-dual (`k = 0`) witness `w = linCombSymp cWit H ∈ C \ {0}` of weight `d ≥ 1`. -/
def checkSelfDualWitness (K : Type) {F : Type} [QField K] [QField F] [tf : TraceField K F]
    {r n : Nat} (H : Fin r → SympVec F n) (cWit : Fin r → K) (d fuelR fuelN : Nat) : Bool :=
  let w : SympVec F n :=
    ⟨fun q => sumRangeField (fun i => if hi : i < r then tf.smulK (cWit ⟨i, hi⟩) ((H ⟨i, hi⟩).x q) else 0) fuelR 0 r,
     fun q => sumRangeField (fun i => if hi : i < r then tf.smulK (cWit ⟨i, hi⟩) ((H ⟨i, hi⟩).z q) else 0) fuelR 0 r⟩
  decide (fastSympWeight w fuelN = d) && decide (1 ≤ d)

theorem selfDual_witness_of_checks {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    {r n : Nat} (H : Fin r → SympVec F n)
    (pivots : Fin r → Fin (2 * tf.deg * n)) (P_inv : Fin r → Fin r → K)
    (cWit : Fin r → K) (d fuelR fuelN : Nat)
    (hfuelR : r ≤ 2 ^ fuelR) (hfuelN : n ≤ 2 ^ fuelN)
    (hpiv : ∀ i, 0 ≤ i → i < 0 + r → ∀ (hi : i < r) (j : Fin r),
      finSum (fun b : Fin r => sympToCoords K (H ⟨i, hi⟩) (pivots b) * P_inv b j) =
      if (⟨i, hi⟩ : Fin r) = j then 1 else 0)
    (hiso : ∀ a, 0 ≤ a → a < 0 + r → ∀ (ha : a < r) (b : Fin r), a < b.val →
      traceSympForm (K := K) (H ⟨a, ha⟩) (H b) = 0)
    (hwit : checkSelfDualWitness K H cWit d fuelR fuelN = true) :
    IsStabilizerGen K H ∧
    stabDual K H (linCombSymp cWit H) ∧
    linCombSymp cWit H ≠ 0 ∧
    sympWeight (linCombSymp cWit H) = d := by
  have hinv : ∀ i j : Fin r,
      finSum (fun b : Fin r => sympToCoords K (H i) (pivots b) * P_inv b j) = if i = j then 1 else 0 :=
    fun i j => hpiv i.val (Nat.zero_le _) (by omega) i.isLt j
  have hiso' : IsTraceIsotropic K H :=
    isTraceIsotropic_of_upper H (fun a b hab => hiso a.val (Nat.zero_le _) (by omega) a.isLt b hab)
  unfold checkSelfDualWitness at hwit
  rw [Bool.and_eq_true] at hwit
  obtain ⟨hwt, hd1⟩ := hwit
  let wExp : SympVec F n :=
    ⟨fun q => sumRangeField (fun i => if hi : i < r then tf.smulK (cWit ⟨i, hi⟩) ((H ⟨i, hi⟩).x q) else 0) fuelR 0 r,
     fun q => sumRangeField (fun i => if hi : i < r then tf.smulK (cWit ⟨i, hi⟩) ((H ⟨i, hi⟩).z q) else 0) fuelR 0 r⟩
  have hwEq : linCombSymp cWit H = wExp := by
    apply SympVec.ext <;> intro q
    · exact finSum_eq_sumRangeField _ _ fuelR hfuelR (fun i => by simp [i.isLt])
    · exact finSum_eq_sumRangeField _ _ fuelR hfuelR (fun i => by simp [i.isLt])
  have hwt' : sympWeight (linCombSymp cWit H) = d := by
    rw [hwEq, ← fastSympWeight_eq wExp fuelN hfuelN]
    exact of_decide_eq_true hwt
  have hne0 : linCombSymp cWit H ≠ 0 := by
    intro hz
    rw [hz, (sympWeight_eq_zero_iff 0).mpr rfl] at hwt'
    have hd := of_decide_eq_true hd1
    omega
  exact ⟨⟨linearIndep_of_pivotInv H pivots P_inv hinv, hiso'⟩,
         stabSubspace_subset_stabDual hiso' ⟨cWit, rfl⟩, hne0, hwt'⟩

end QecCert

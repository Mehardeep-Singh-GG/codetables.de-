import QecCert.Reflection.Stabilizer

/-!
# Reflection Bridge C2: small-`n` exhaustive stabilizer minimum distance

For small stabilizer codes (such as `[[5,1,3]]_2`, `[[9,1,3]]_2`, `[[4,0,3]]_3`),
`enumStabBelow` walks all `SympVec F n` vectors of symplectic weight `≤ d - 1` by recursive
coordinate branching, proving:
* `stabilizer_pure_of_checks`: `IsPureStabilizerCode K F n k d H` (every nonzero `v ∈ C^{⊥_ts}`
  has weight `≥ d`), valid for all `k ≤ n` including `k = 0`;
* `stabilizer_code_of_checks`: `IsStabilizerCode K F n k d H` (`0 < k`, allowing degenerate
  stabilizers of weight `< d`, checking `v ∈ C^{⊥_ts} \ C`).
-/

namespace QecCert

/-- Check a predicate on all nonzero pairs `(x, z) ∈ elems × elems`. -/
def allNonzeroPairs {F : Type} [QField F] (elems : List F) (P : F → F → Bool) : Bool :=
  elems.all fun x => elems.all fun z => if x == 0 && z == 0 then true else P x z

theorem of_allNonzeroPairs {F : Type} [QField F] (elems : List F)
    (helems : ∀ f : F, f ∈ elems) (P : F → F → Bool)
    (h : allNonzeroPairs elems P = true) :
    ∀ x z : F, ¬ (x = 0 ∧ z = 0) → P x z = true := by
  intro x z hnz
  unfold allNonzeroPairs at h
  have hx := List.all_eq_true.mp h x (helems x)
  have hz := List.all_eq_true.mp hx z (helems z)
  have hfalse : (x == 0 && z == 0) = false := by
    cases hx0 : x == 0
    · simp
    · cases hz0 : z == 0
      · simp
      · exact False.elim (hnz ⟨beq_iff_eq.mp hx0, beq_iff_eq.mp hz0⟩)
  rw [hfalse] at hz
  exact hz

/-- Check if `v ∈ rowSpan_K(H)` via its unique pivot projection and coordinate comparison. -/
def inRowSpanCheck (K : Type) {F : Type} [QField K] [QField F] [tf : TraceField K F]
    {r n : Nat} (H : Fin r → SympVec F n)
    (pivots : Fin r → Fin (2 * tf.deg * n)) (P_inv : Fin r → Fin r → K)
    (fuelR fuelCols : Nat) (v : SympVec F n) : Bool :=
  allRange (fun col =>
    if hc : col < 2 * tf.deg * n then
      let lhs := sympToCoords K v ⟨col, hc⟩
      let rhs := sumRangeField (fun j =>
        if hj : j < r then
          sumRangeField (fun b =>
            if hb : b < r then sympToCoords K v (pivots ⟨b, hb⟩) * P_inv ⟨b, hb⟩ ⟨j, hj⟩ else 0) fuelR 0 r
          * sympToCoords K (H ⟨j, hj⟩) ⟨col, hc⟩
        else 0) fuelR 0 r
      decide (lhs = rhs)
    else true) fuelCols 0 (2 * tf.deg * n)

theorem of_inRowSpanCheck {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    {r n : Nat} (H : Fin r → SympVec F n)
    (pivots : Fin r → Fin (2 * tf.deg * n)) (P_inv : Fin r → Fin r → K)
    (fuelR fuelCols : Nat) (hfuelR : r ≤ 2 ^ fuelR)
    (v : SympVec F n)
    (h : inRowSpanCheck K H pivots P_inv fuelR fuelCols v = true) :
    stabSubspace K H v := by
  let c : Fin r → K := fun j =>
    finSum (fun b : Fin r => sympToCoords K v (pivots b) * P_inv b j)
  refine ⟨c, ?_⟩
  rw [← sympOfCoords_toCoords (K := K) v, ← sympOfCoords_toCoords (K := K) (linCombSymp c H)]
  congr 1
  funext col
  unfold inRowSpanCheck at h
  have hcol := forall_lt_of_allRange _ fuelCols (2 * tf.deg * n) h col.val col.isLt
  simp only [col.isLt, ↓reduceDIte] at hcol
  have heq := of_decide_eq_true hcol
  rw [sympToCoords_linComb, heq]
  exact (finSum_eq_sumRangeField
    (fun j : Fin r => c j * sympToCoords K (H j) col)
    (fun j => if hj : j < r then
      sumRangeField (fun b =>
        if hb : b < r then sympToCoords K v (pivots ⟨b, hb⟩) * P_inv ⟨b, hb⟩ ⟨j, hj⟩ else 0) fuelR 0 r
      * sympToCoords K (H ⟨j, hj⟩) col
    else 0) fuelR hfuelR (fun j => by
      simp only [j.isLt, ↓reduceDIte]
      congr 1
      exact finSum_eq_sumRangeField
        (fun b : Fin r => sympToCoords K v (pivots b) * P_inv b j)
        (fun b => if hb : b < r then sympToCoords K v (pivots ⟨b, hb⟩) * P_inv ⟨b, hb⟩ ⟨j.val, j.isLt⟩ else 0)
        fuelR hfuelR (fun b => by simp [b.isLt]))).symm

/-- Functional point update. -/
def updateFin {α : Type} {n : Nat} (f : Fin n → α) (idx : Nat) (val : α) : Fin n → α :=
  fun i => if i.val = idx then val else f i

theorem updateFin_same {α : Type} {n : Nat} (f : Fin n → α) {idx : Nat} (val : α)
    (h : idx < n) : updateFin f idx val ⟨idx, h⟩ = val := by
  simp [updateFin]

theorem updateFin_of_gt {α : Type} {n : Nat} (f : Fin n → α) (idx : Nat) (val : α)
    {i : Fin n} (h : idx < i.val) : updateFin f idx val i = f i := by
  have hne : i.val ≠ idx := by omega
  simp [updateFin, hne]

/-- Walk all `SympVec F n` vectors of symplectic weight `≤ maxW` and check that any vector in
    `C^{⊥_ts}` is either `0` (`pureMode = true`) or in `rowSpan_K(H)` (`pureMode = false`). -/
def enumStabBelow (K : Type) {F : Type} [QField K] [QField F] [tf : TraceField K F]
    (elems : List F) {r n : Nat} (H : Fin r → SympVec F n)
    (pivots : Fin r → Fin (2 * tf.deg * n)) (P_inv : Fin r → Fin r → K)
    (pureMode : Bool) (fuelR fuelN fuelCols : Nat) :
    Nat → Nat → (Fin n → F) → (Fin n → F) → Bool
  | 0, _, xs, zs =>
    let v : SympVec F n := ⟨xs, zs⟩
    let isDual := allRange (fun i =>
      if hi : i < r then decide (fastTraceSympForm K (H ⟨i, hi⟩) v fuelN = 0) else true) fuelR 0 r
    if !isDual then true
    else if pureMode then
      decide (fastSympWeight v fuelN = 0)
    else
      inRowSpanCheck K H pivots P_inv fuelR fuelCols v
  | m + 1, maxW, xs, zs =>
    enumStabBelow K elems H pivots P_inv pureMode fuelR fuelN fuelCols m maxW
      (updateFin xs m 0) (updateFin zs m 0) &&
    (match maxW with
     | 0 => true
     | w' + 1 => allNonzeroPairs elems fun x z =>
       enumStabBelow K elems H pivots P_inv pureMode fuelR fuelN fuelCols m w'
         (updateFin xs m x) (updateFin zs m z))

/-- Prefix symplectic weight on coordinates `0 .. m - 1`. -/
def prefixWeightF {F : Type} [QField F] {n : Nat} (v : SympVec F n) : (m : Nat) → m ≤ n → Nat
  | 0, _ => 0
  | m + 1, hm => prefixWeightF v m (by omega) + coordWeight (v.x ⟨m, hm⟩) (v.z ⟨m, hm⟩)

theorem prefixWeightF_full {F : Type} [QField F] {n : Nat} (v : SympVec F n) :
    prefixWeightF v n (Nat.le_refl n) = sympWeight v := by
  have h : ∀ (m : Nat) (hm : m ≤ n),
      prefixWeightF v m hm =
      sympWeight (⟨fun i : Fin m => v.x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩,
                   fun i : Fin m => v.z ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩⟩ : SympVec F m) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      simp only [prefixWeightF]
      rw [ih (by omega)]
      rfl
  exact h n (Nat.le_refl n)

theorem of_enumStabBelow {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    (elems : List F) (helems : ∀ f : F, f ∈ elems)
    {r n : Nat} (H : Fin r → SympVec F n)
    (pivots : Fin r → Fin (2 * tf.deg * n)) (P_inv : Fin r → Fin r → K)
    (pureMode : Bool) (fuelR fuelN fuelCols : Nat)
    (hfuelR : r ≤ 2 ^ fuelR) (hfuelN : n ≤ 2 ^ fuelN)
    (v : SympVec F n) :
    ∀ (m : Nat) (hm : m ≤ n) (maxW : Nat) (xs zs : Fin n → F),
      (∀ i : Fin n, m ≤ i.val → xs i = v.x i ∧ zs i = v.z i) →
      prefixWeightF v m hm ≤ maxW →
      enumStabBelow K elems H pivots P_inv pureMode fuelR fuelN fuelCols m maxW xs zs = true →
      stabDual K H v →
      (if pureMode then v = 0 else stabSubspace K H v)
  | 0, _, _, xs, zs, hagree, _, henum, hdual => by
    have hv : (⟨xs, zs⟩ : SympVec F n) = v :=
      SympVec.ext (fun i => (hagree i (Nat.zero_le _)).1) (fun i => (hagree i (Nat.zero_le _)).2)
    have hv : (⟨xs, zs⟩ : SympVec F n) = v :=
      SympVec.ext (fun i => (hagree i (Nat.zero_le _)).1) (fun i => (hagree i (Nat.zero_le _)).2)
    unfold enumStabBelow at henum
    rw [hv] at henum
    have hdual_b : allRange (fun i =>
        if hi : i < r then decide (fastTraceSympForm K (H ⟨i, hi⟩) v fuelN = 0) else true) fuelR 0 r = true := by
      apply allRange_of_forall _ fuelR 0 r hfuelR
      intro i hlo hhi
      have hi : i < r := by omega
      simp only [hi, ↓reduceDIte]
      rw [fastTraceSympForm_eq (H ⟨i, hi⟩) v fuelN hfuelN]
      exact decide_eq_true (hdual ⟨i, hi⟩)
    dsimp only at henum
    rw [hdual_b] at henum
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at henum
    cases pureMode
    · simp only [Bool.false_eq_true, ↓reduceIte] at henum ⊢
      exact of_inRowSpanCheck H pivots P_inv fuelR fuelCols hfuelR v henum
    · simp only [↓reduceIte] at henum ⊢
      rw [fastSympWeight_eq v fuelN hfuelN] at henum
      exact (sympWeight_eq_zero_iff v).mp (of_decide_eq_true henum)
  | m + 1, hm, maxW, xs, zs, hagree, hwt, henum, hdual => by
    unfold enumStabBelow at henum
    rw [Bool.and_eq_true] at henum
    obtain ⟨h0, hnz⟩ := henum
    have hstep : ∀ (x z : F), v.x ⟨m, hm⟩ = x → v.z ⟨m, hm⟩ = z →
        ∀ i : Fin n, m ≤ i.val →
          updateFin xs m x i = v.x i ∧ updateFin zs m z i = v.z i := by
      intro x z hx hz i hi
      by_cases him : i.val = m
      · have hieq : i = ⟨m, hm⟩ := Fin.ext him
        rw [hieq, updateFin_same, updateFin_same, hx, hz]
        exact ⟨rfl, rfl⟩
      · have hgt : m < i.val := by omega
        rw [updateFin_of_gt _ _ _ hgt, updateFin_of_gt _ _ _ hgt]
        exact hagree i (by omega)
    by_cases hzero : v.x ⟨m, hm⟩ = 0 ∧ v.z ⟨m, hm⟩ = 0
    · have hcw0 : coordWeight (v.x ⟨m, hm⟩) (v.z ⟨m, hm⟩) = 0 := by
        unfold coordWeight; simp [hzero]
      have hwt' : prefixWeightF v m (by omega) ≤ maxW := by
        simp only [prefixWeightF, hcw0, Nat.add_zero] at hwt; exact hwt
      exact of_enumStabBelow elems helems H pivots P_inv pureMode fuelR fuelN fuelCols hfuelR hfuelN v
        m (by omega) maxW (updateFin xs m 0) (updateFin zs m 0)
        (hstep 0 0 hzero.1 hzero.2) hwt' h0 hdual
    · have hcw1 : coordWeight (v.x ⟨m, hm⟩) (v.z ⟨m, hm⟩) = 1 := by
        unfold coordWeight; simp [hzero]
      cases maxW with
      | zero => simp only [prefixWeightF, hcw1] at hwt; omega
      | succ w' =>
        have hwt' : prefixWeightF v m (by omega) ≤ w' := by
          simp only [prefixWeightF, hcw1] at hwt; omega
        have hb := of_allNonzeroPairs elems helems _ hnz (v.x ⟨m, hm⟩) (v.z ⟨m, hm⟩) hzero
        exact of_enumStabBelow elems helems H pivots P_inv pureMode fuelR fuelN fuelCols hfuelR hfuelN v
          m (by omega) w' (updateFin xs m (v.x ⟨m, hm⟩)) (updateFin zs m (v.z ⟨m, hm⟩))
          (hstep _ _ rfl rfl) hwt' hb hdual

theorem stabilizer_pure_of_checks {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    (elems : List F) (helems : ∀ f : F, f ∈ elems)
    {n k d : Nat} (H : Fin (tf.deg * (n - k)) → SympVec F n)
    (pivots : Fin (tf.deg * (n - k)) → Fin (2 * tf.deg * n))
    (P_inv : Fin (tf.deg * (n - k)) → Fin (tf.deg * (n - k)) → K)
    (hkn : k ≤ n) (fuelR fuelN fuelCols : Nat)
    (hfuelR : tf.deg * (n - k) ≤ 2 ^ fuelR) (hfuelN : n ≤ 2 ^ fuelN)
    (hgen : IsStabilizerGen K H)
    (hcheck : d = 0 ∨
      enumStabBelow K elems H pivots P_inv true fuelR fuelN fuelCols n (d - 1)
        (fun _ => 0) (fun _ => 0) = true) :
    IsPureStabilizerCode K F n k d H := by
  refine ⟨hkn, hgen, fun v hdual hv0 => ?_⟩
  rcases hcheck with rfl | henum
  · exact Nat.zero_le _
  · by_cases hlt : sympWeight v < d
    · have hle : prefixWeightF v n (Nat.le_refl n) ≤ d - 1 := by
        rw [prefixWeightF_full]; omega
      have hv_zero := of_enumStabBelow elems helems H pivots P_inv true fuelR fuelN fuelCols
        hfuelR hfuelN v n (Nat.le_refl n) (d - 1) (fun _ => 0) (fun _ => 0)
        (fun i hi => by have _ := i.isLt; omega) hle henum hdual
      simp only [↓reduceIte] at hv_zero
      exact False.elim (hv0 hv_zero)
    · omega

theorem stabilizer_code_of_checks {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    (elems : List F) (helems : ∀ f : F, f ∈ elems)
    {n k d : Nat} (H : Fin (tf.deg * (n - k)) → SympVec F n)
    (pivots : Fin (tf.deg * (n - k)) → Fin (2 * tf.deg * n))
    (P_inv : Fin (tf.deg * (n - k)) → Fin (tf.deg * (n - k)) → K)
    (hkn : k ≤ n) (hkpos : 0 < k) (fuelR fuelN fuelCols : Nat)
    (hfuelR : tf.deg * (n - k) ≤ 2 ^ fuelR) (hfuelN : n ≤ 2 ^ fuelN)
    (hgen : IsStabilizerGen K H)
    (hcheck : d = 0 ∨
      enumStabBelow K elems H pivots P_inv false fuelR fuelN fuelCols n (d - 1)
        (fun _ => 0) (fun _ => 0) = true) :
    IsStabilizerCode K F n k d H := by
  refine ⟨hkn, hgen, fun v hlog => ?_⟩
  rcases hcheck with rfl | henum
  · exact Nat.zero_le _
  · by_cases hlt : sympWeight v < d
    · have hle : prefixWeightF v n (Nat.le_refl n) ≤ d - 1 := by
        rw [prefixWeightF_full]; omega
      have hk0 : k ≠ 0 := Nat.ne_of_gt hkpos
      unfold IsNontrivialLogical at hlog
      simp only [hk0, ↓reduceIte] at hlog
      have hv_sub := of_enumStabBelow elems helems H pivots P_inv false fuelR fuelN fuelCols
        hfuelR hfuelN v n (Nat.le_refl n) (d - 1) (fun _ => 0) (fun _ => 0)
        (fun i hi => by have _ := i.isLt; omega) hle henum hlog.1
      simp only [Bool.false_eq_true, ↓reduceIte] at hv_sub
      exact False.elim (hlog.2 hv_sub)
    · omega

/-! ### Exhaustive element lists for `Fp p`, `F4`, `F8` -/

def elemsFp2 : List (Fp 2) := [0, 1]
theorem mem_elemsFp2 (x : Fp 2) : x ∈ elemsFp2 := by
  revert x; decide

def elemsFp3 : List (Fp 3) := [0, 1, 2]
theorem mem_elemsFp3 (x : Fp 3) : x ∈ elemsFp3 := by
  revert x; decide

def elemsFp5 : List (Fp 5) := [0, 1, 2, 3, 4]
theorem mem_elemsFp5 (x : Fp 5) : x ∈ elemsFp5 := by
  revert x; decide

def elemsFp7 : List (Fp 7) := [0, 1, 2, 3, 4, 5, 6]
theorem mem_elemsFp7 (x : Fp 7) : x ∈ elemsFp7 := by
  revert x; decide

def elemsF4 : List F4 :=
  [F4.ofCode ⟨0, by decide⟩, F4.ofCode ⟨1, by decide⟩,
   F4.ofCode ⟨2, by decide⟩, F4.ofCode ⟨3, by decide⟩]

theorem mem_elemsF4 (x : F4) : x ∈ elemsF4 := by
  rw [← F4.ofCode_toCode x]
  rcases F4.toCode x with ⟨v, hv⟩
  match v with
  | 0 => simp [elemsF4] | 1 => simp [elemsF4] | 2 => simp [elemsF4] | 3 => simp [elemsF4]
  | v + 4 => omega

def elemsF8 : List F8 :=
  [F8.ofCode ⟨0, by decide⟩, F8.ofCode ⟨1, by decide⟩,
   F8.ofCode ⟨2, by decide⟩, F8.ofCode ⟨3, by decide⟩,
   F8.ofCode ⟨4, by decide⟩, F8.ofCode ⟨5, by decide⟩,
   F8.ofCode ⟨6, by decide⟩, F8.ofCode ⟨7, by decide⟩]

theorem mem_elemsF8 (x : F8) : x ∈ elemsF8 := by
  rw [← F8.ofCode_toCode x]
  rcases F8.toCode x with ⟨v, hv⟩
  match v with
  | 0 => simp [elemsF8] | 1 => simp [elemsF8] | 2 => simp [elemsF8] | 3 => simp [elemsF8]
  | 4 => simp [elemsF8] | 5 => simp [elemsF8] | 6 => simp [elemsF8] | 7 => simp [elemsF8]
  | v + 8 => omega

end QecCert

/-
  QecCert/Propagation.lean
  Self-contained finite-dimensional linear algebra over `QField K` and formal proofs
  of the exact quantum stabilizer code propagation and coupling theorems:
    1. Subcode Rule: `[[n, k, d]]_q → [[n, k-1, ≥ d]]_q` (`k ≥ 1` pure, or `k ≥ 2` general)
    2. Lengthening Rule: `[[n, k, d]]_q → [[n+1, k, ≥ d]]_q` (`k ≥ 1`)
    3. Pure Puncturing Rule: `[[n, k, d]]_q (pure, n ≥ 1, d ≥ 2) → [[n-1, k+1, ≥ d-1]]_q (pure)`
    4. Shortening Coupling Theorem: `¬∃ [[23, 1, 9]]_2 (Type II) → ¬∃ [[24, 0, 10]]_2 (Type II)`
       (proved in both `≥ d` and exact-distance `= d` forms).

  Zero external dependencies, zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/

import QecCert.Symplectic

namespace QecCert

def congrArg₂ {α β γ : Type} (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ = a₂) (hb : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ := by
  subst ha; subst hb; rfl

theorem finSum_cast {α : Type} [Zero α] [Add α] {m₁ m₂ : Nat} (heq : m₁ = m₂) (f : Fin m₂ → α) :
    finSum (fun i : Fin m₁ => f (Fin.cast heq i)) = finSum f := by
  subst heq; rfl

theorem finSum_add_split {K : Type} [QField K] (A B : Nat) (g : Fin (A + B) → K) :
    finSum g =
    finSum (fun a : Fin A => g ⟨a.val, by have ha := a.isLt; omega⟩) +
    finSum (fun b : Fin B => g ⟨A + b.val, by have hb := b.isLt; omega⟩) := by
  induction B with
  | zero =>
    simp only [finSum, QField.add_zero]
    rfl
  | succ B ih =>
    change finSum (fun j : Fin (A + B) => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) +
           g ⟨A + B, Nat.lt_succ_self (A + B)⟩ =
           finSum (fun a : Fin A => g ⟨a.val, by have ha := a.isLt; omega⟩) +
           (finSum (fun b : Fin B => g ⟨A + b.val, by have hb := b.isLt; omega⟩) +
            g ⟨A + B, by omega⟩)
    rw [ih (fun j : Fin (A + B) => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩), QField.add_assoc]

/-! ## 1. Self-Contained Finite-Dimensional Linear Algebra over `QField K` -/

abbrev KVec (K : Type) (N : Nat) := Fin N → K

section LinearAlgebra

variable {K : Type} [QField K]

def kZero (N : Nat) : KVec K N := fun _ => 0

def kAdd {N : Nat} (u v : KVec K N) : KVec K N := fun j => u j + v j

def kSub {N : Nat} (u v : KVec K N) : KVec K N := fun j => u j - v j

def kSmul {N : Nat} (a : K) (u : KVec K N) : KVec K N := fun j => a * u j

def kStdBasis {N : Nat} (i : Fin N) : KVec K N := fun j => if j = i then 1 else 0

def kdot {N : Nat} (u v : KVec K N) : K :=
  finSum (fun j => u j * v j)

def kComb {r N : Nat} (c : Fin r → K) (B : Fin r → KVec K N) : KVec K N :=
  fun j => finSum (fun i => c i * B i j)

def KLinearIndep {r N : Nat} (B : Fin r → KVec K N) : Prop :=
  ∀ c : Fin r → K, kComb c B = kZero N → ∀ i : Fin r, c i = 0

def kSpan {r N : Nat} (B : Fin r → KVec K N) (v : KVec K N) : Prop :=
  ∃ c : Fin r → K, v = kComb c B

theorem kdot_comm {N : Nat} (u v : KVec K N) : kdot u v = kdot v u :=
  finSum_congr (fun j => QField.mul_comm (u j) (v j))

theorem kdot_zero_right {N : Nat} (u : KVec K N) : kdot u (kZero N) = 0 := by
  unfold kdot kZero
  rw [finSum_congr (g := fun _ => 0)]
  · exact finSum_zero N
  · intro j; exact QField.mul_zero (u j)

theorem kdot_add_right {N : Nat} (u v₁ v₂ : KVec K N) :
    kdot u (kAdd v₁ v₂) = kdot u v₁ + kdot u v₂ := by
  unfold kdot kAdd
  rw [← finSum_add]
  exact finSum_congr (fun j => QField.left_distrib (u j) (v₁ j) (v₂ j))

theorem kdot_sub_right {N : Nat} (u v₁ v₂ : KVec K N) :
    kdot u (kSub v₁ v₂) = kdot u v₁ - kdot u v₂ := by
  unfold kdot kSub
  rw [← finSum_sub]
  exact finSum_congr (fun j => QField.mul_sub (u j) (v₁ j) (v₂ j))

theorem kdot_smul_right {N : Nat} (u : KVec K N) (a : K) (v : KVec K N) :
    kdot u (kSmul a v) = a * kdot u v := by
  unfold kdot kSmul
  rw [← finSum_mul_left]
  apply finSum_congr
  intro j
  rw [← QField.mul_assoc, QField.mul_comm (u j) a, QField.mul_assoc]

theorem kdot_kComb_right {r N : Nat} (u : KVec K N) (c : Fin r → K) (B : Fin r → KVec K N) :
    kdot u (kComb c B) = finSum (fun i => c i * kdot u (B i)) := by
  unfold kdot kComb
  have h1 : (fun j => u j * finSum (fun i => c i * B i j)) =
      (fun j => finSum (fun i => c i * (u j * B i j))) := by
    funext j
    rw [← finSum_mul_left]
    apply finSum_congr
    intro i
    rw [← QField.mul_assoc, QField.mul_comm (u j) (c i), QField.mul_assoc]
  rw [h1, finSum_comm]
  exact finSum_congr (fun i => finSum_mul_left (c i) (fun j => u j * B i j))

theorem kdot_kComb_left {r N : Nat} (c : Fin r → K) (B : Fin r → KVec K N) (v : KVec K N) :
    kdot (kComb c B) v = finSum (fun i => c i * kdot (B i) v) := by
  rw [kdot_comm, kdot_kComb_right]
  exact finSum_congr (fun i => congrArg (fun x => c i * x) (kdot_comm v (B i)))

theorem kdot_stdBasis_right {N : Nat} (u : KVec K N) (j : Fin N) :
    kdot u (kStdBasis j) = u j := by
  unfold kdot kStdBasis
  have h : (fun k : Fin N => u k * (if k = j then (1 : K) else 0)) =
      (fun k : Fin N => if k = j then u j else 0) := by
    funext k
    by_cases hk : k = j
    · subst hk; simp [QField.mul_one]
    · simp [hk, QField.mul_zero]
  rw [h, finSum_single]

theorem kComb_stdBasis {N : Nat} (v : KVec K N) :
    kComb v (fun i => kStdBasis (K := K) i) = v := by
  funext j
  unfold kComb kStdBasis
  have h : (fun i : Fin N => v i * (if j = i then (1 : K) else 0)) =
      (fun i : Fin N => if i = j then v j else 0) := by
    funext i
    by_cases hi : i = j
    · subst hi; simp [QField.mul_one]
    · have hji : j ≠ i := fun h => hi h.symm
      simp [hi, hji, QField.mul_zero]
  rw [h, finSum_single]

theorem stdBasis_KLinearIndep (N : Nat) : KLinearIndep (fun i : Fin N => kStdBasis (K := K) i) := by
  intro c hc i
  have h := congrFun hc i
  rw [kComb_stdBasis] at h
  exact h

/-! ### `skipFin` Index Surgery for Pivot Elimination -/

/-- Order-preserving injection `Fin d → Fin (d + 1)` omitting `p`. -/
def skipFin {d : Nat} (p : Fin (d + 1)) (t : Fin d) : Fin (d + 1) :=
  if t.val < p.val then
    ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩
  else
    ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩

/-- Inverse of `skipFin p` on `{ i : Fin (d + 1) // i ≠ p }`. -/
def predFin {d : Nat} (p i : Fin (d + 1)) (hne : i ≠ p) : Fin d :=
  if h : i.val < p.val then
    ⟨i.val, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ p.isLt)⟩
  else
    ⟨i.val - 1, by
      have hne_val : i.val ≠ p.val := fun hv => hne (Fin.ext hv)
      have _ := i.isLt
      omega⟩

theorem skipFin_ne {d : Nat} (p : Fin (d + 1)) (t : Fin d) : skipFin p t ≠ p := by
  intro heq
  have hv := congrArg Fin.val heq
  by_cases ht : t.val < p.val <;> simp [skipFin, ht] at hv <;> omega

theorem skipFin_predFin {d : Nat} (p i : Fin (d + 1)) (hne : i ≠ p) :
    skipFin p (predFin p i hne) = i := by
  have hne_val : i.val ≠ p.val := fun hv => hne (Fin.ext hv)
  apply Fin.ext
  unfold skipFin predFin
  by_cases h : i.val < p.val
  · simp [h]
  · simp only [h, ↓reduceDIte]
    have hnot : ¬ (i.val - 1 < p.val) := by omega
    simp only [hnot, ↓reduceIte]
    omega

theorem predFin_skipFin {d : Nat} (p : Fin (d + 1)) (t : Fin d) :
    predFin p (skipFin p t) (skipFin_ne p t) = t := by
  apply Fin.ext
  unfold predFin skipFin
  by_cases h : t.val < p.val
  · simp [h]
  · have hnot : ¬ (t.val + 1 < p.val) := by omega
    simp [h, hnot]

theorem finSum_extract_at : {d : Nat} → (p : Fin (d + 1)) → (f : Fin (d + 1) → K) →
    finSum f = f p + finSum (fun t : Fin d => f (skipFin p t))
  | 0, p, f => by
    have hp : p = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp p.isLt)
    subst hp
    simp only [finSum]
    rw [QField.zero_add, QField.add_zero]
  | d + 1, p, f => by
    by_cases hp : p.val = d + 1
    · have hpeq : p = ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ := Fin.ext hp
      subst hpeq
      change finSum (fun t : Fin (d + 1) => f ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) +
             f ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ =
             f ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ +
             finSum (fun t : Fin (d + 1) => f (skipFin ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ t))
      rw [QField.add_comm]
      apply congrArg (fun s => f ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ + s)
      apply finSum_congr
      intro t
      apply congrArg f
      unfold skipFin
      simp [t.isLt]
    · have hplt : p.val < d + 1 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ p.isLt) hp
      let p' : Fin (d + 1) := ⟨p.val, hplt⟩
      let f' : Fin (d + 1) → K := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have ih := finSum_extract_at p' f'
      change finSum f' + f ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ =
             f p + (finSum (fun t : Fin d => f (skipFin p ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩)) +
                    f (skipFin p ⟨d, Nat.lt_succ_self d⟩))
      rw [ih]
      have hfp : f' p' = f p := congrArg f (Fin.ext rfl)
      have hlast : skipFin p ⟨d, Nat.lt_succ_self d⟩ = ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ := by
        apply Fin.ext
        unfold skipFin
        have hnot : ¬ (d < p.val) := by omega
        simp [hnot]
      have hsum : finSum (fun t : Fin d => f' (skipFin p' t)) =
          finSum (fun t : Fin d => f (skipFin p ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩)) := by
        apply finSum_congr
        intro t
        apply congrArg f
        apply Fin.ext
        by_cases ht : t.val < p.val
        · simp [skipFin, p', ht]
        · simp [skipFin, p', ht]
      rw [hfp, hlast, hsum, QField.add_assoc]

/-! ### Gaussian Elimination Kernel Basis & Right-Inverse Theorems -/

/-- **General Kernel Basis Theorem:**
    Every homogeneous linear system `M : Fin s → KVec K N` over a `QField K` has a
    linearly independent kernel basis `B : Fin d → KVec K N` of dimension `d ≥ N - s`. -/
theorem kernel_basis (s N : Nat) (M : Fin s → KVec K N) :
    ∃ (d : Nat) (B : Fin d → KVec K N),
      N ≤ d + s ∧
      KLinearIndep B ∧
      (∀ v : KVec K N, (∀ i : Fin s, kdot (M i) v = 0) ↔ kSpan B v) := by
  induction s with
  | zero =>
    refine ⟨N, fun i => kStdBasis i, Nat.le_refl N, stdBasis_KLinearIndep N, fun v => ?_⟩
    constructor
    · intro _; exact ⟨v, (kComb_stdBasis v).symm⟩
    · intro _ i; exact Fin.elim0 i
  | succ s ih =>
    let M' : Fin s → KVec K N := fun i => M ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let rowLast : KVec K N := M ⟨s, Nat.lt_succ_self s⟩
    rcases ih M' with ⟨d₀, B₀, hdim₀, hind₀, hker₀⟩
    let a : Fin d₀ → K := fun l => kdot rowLast (B₀ l)
    by_cases hall : ∀ l : Fin d₀, a l = 0
    · refine ⟨d₀, B₀, by omega, hind₀, fun v => ?_⟩
      constructor
      · intro hv
        exact (hker₀ v).mp (fun i => hv ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      · intro hspan i
        by_cases his : i.val = s
        · have hieq : i = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext his
          subst hieq
          rcases hspan with ⟨c, rfl⟩
          rw [kdot_kComb_right]
          rw [finSum_congr (g := fun _ => 0)]
          · exact finSum_zero d₀
          · intro l
            change c l * a l = 0
            rw [hall l, QField.mul_zero]
        · have hilt : i.val < s := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) his
          exact (hker₀ v).mpr hspan ⟨i.val, hilt⟩
    · have hex : ∃ p : Fin d₀, a p ≠ 0 := by
        match decExistsFin d₀ (fun p => a p ≠ 0) with
        | isTrue h => exact h
        | isFalse hno =>
          apply False.elim (hall (fun l => ?_))
          by_cases hl : a l = 0
          · exact hl
          · exact False.elim (hno ⟨l, hl⟩)
      rcases hex with ⟨p, hap⟩
      cases d₀ with
      | zero => exact Fin.elim0 p
      | succ d =>
        let B : Fin d → KVec K N := fun t =>
          kSub (B₀ (skipFin p t)) (kSmul (a (skipFin p t) * (a p)⁻¹) (B₀ p))
        refine ⟨d, B, by omega, ?_, ?_⟩
        · -- Linear independence of `B`
          intro γ hγ
          let c : Fin (d + 1) → K := fun l =>
            if hlp : l = p then
              -(finSum (fun t : Fin d => γ t * (a (skipFin p t) * (a p)⁻¹)))
            else
              γ (predFin p l hlp)
          have hcB₀ : kComb c B₀ = kZero N := by
            funext j
            unfold kComb
            rw [finSum_extract_at p]
            have hcp : c p = -(finSum (fun t : Fin d => γ t * (a (skipFin p t) * (a p)⁻¹))) := by
              simp [c]
            have hcskip : ∀ t : Fin d, c (skipFin p t) = γ t := by
              intro t
              simp only [c, skipFin_ne p t, ↓reduceDIte, predFin_skipFin]
            have hj := congrFun hγ j
            unfold kComb B kSub kSmul kZero at hj
            rw [hcp, QField.neg_mul, ← finSum_mul_right, ← finSum_neg, QField.add_comm, ← finSum_add]
            have hcongr : (fun t : Fin d =>
                c (skipFin p t) * B₀ (skipFin p t) j +
                -(γ t * (a (skipFin p t) * (a p)⁻¹) * B₀ p j)) =
                (fun t : Fin d =>
                γ t * (B₀ (skipFin p t) j - (a (skipFin p t) * (a p)⁻¹) * B₀ p j)) := by
              funext t
              rw [hcskip t, QField.mul_sub, QField.sub_eq_add_neg, QField.mul_assoc]
            rw [hcongr]
            exact hj
          intro t
          have h0 := hind₀ c hcB₀ (skipFin p t)
          simp only [c, skipFin_ne p t, ↓reduceDIte, predFin_skipFin] at h0
          exact h0
        · -- Exact kernel equivalence
          intro v
          constructor
          · intro hv
            have hv' : kSpan B₀ v := (hker₀ v).mp (fun i => hv ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
            rcases hv' with ⟨c, rfl⟩
            have hlast : kdot rowLast (kComb c B₀) = 0 := hv ⟨s, Nat.lt_succ_self s⟩
            rw [kdot_kComb_right, finSum_extract_at p] at hlast
            -- `c p * a p + ∑_t c (skipFin p t) * a (skipFin p t) = 0`
            have hcp : c p = -(finSum (fun t : Fin d => c (skipFin p t) * (a (skipFin p t) * (a p)⁻¹))) := by
              have h1 : c p * a p = -(finSum (fun t : Fin d => c (skipFin p t) * a (skipFin p t))) := by
                apply QField.add_right_cancel (a := finSum (fun t : Fin d => c (skipFin p t) * a (skipFin p t)))
                rw [hlast, QField.neg_add_cancel]
              have h2 : (c p * a p) * (a p)⁻¹ =
                  -(finSum (fun t : Fin d => c (skipFin p t) * a (skipFin p t))) * (a p)⁻¹ :=
                congrArg (fun x => x * (a p)⁻¹) h1
              rw [QField.mul_assoc, QField.mul_inv_cancel _ hap, QField.mul_one,
                  QField.neg_mul, ← finSum_mul_right] at h2
              rw [h2]
              apply congrArg Neg.neg
              exact finSum_congr (fun t => QField.mul_assoc _ _ _)
            refine ⟨fun t => c (skipFin p t), ?_⟩
            funext j
            unfold kComb B kSub kSmul
            rw [finSum_extract_at p, hcp, QField.neg_mul, ← finSum_mul_right, ← finSum_neg,
                QField.add_comm, ← finSum_add]
            apply finSum_congr
            intro t
            rw [QField.mul_sub, QField.sub_eq_add_neg, QField.mul_assoc]
          · rintro ⟨γ, rfl⟩ i
            have hB_in_ker : ∀ t : Fin d, (∀ i' : Fin s, kdot (M' i') (B t) = 0) ∧ kdot rowLast (B t) = 0 := by
              intro t
              constructor
              · intro i'
                have h1 : kdot (M' i') (B₀ (skipFin p t)) = 0 :=
                  (hker₀ _).mpr ⟨fun l => if l = skipFin p t then 1 else 0, by
                    funext j; unfold kComb
                    have h : (fun l => (if l = skipFin p t then (1 : K) else 0) * B₀ l j) =
                        (fun l => if l = skipFin p t then B₀ (skipFin p t) j else 0) := by
                      funext l
                      by_cases hl : l = skipFin p t
                      · subst hl; simp [QField.one_mul]
                      · simp [hl, QField.zero_mul]
                    rw [h, finSum_single]⟩ i'
                have h2 : kdot (M' i') (B₀ p) = 0 :=
                  (hker₀ _).mpr ⟨fun l => if l = p then 1 else 0, by
                    funext j; unfold kComb
                    have h : (fun l => (if l = p then (1 : K) else 0) * B₀ l j) =
                        (fun l => if l = p then B₀ p j else 0) := by
                      funext l
                      by_cases hl : l = p
                      · subst hl; simp [QField.one_mul]
                      · simp [hl, QField.zero_mul]
                    rw [h, finSum_single]⟩ i'
                unfold B
                rw [kdot_sub_right, kdot_smul_right, h1, h2, QField.mul_zero, QField.sub_zero]
              · unfold B
                rw [kdot_sub_right, kdot_smul_right]
                change a (skipFin p t) - (a (skipFin p t) * (a p)⁻¹) * a p = 0
                rw [QField.mul_assoc, QField.inv_mul_cancel hap, QField.mul_one, QField.sub_self]
            rw [kdot_kComb_right]
            rw [finSum_congr (g := fun _ => 0)]
            · exact finSum_zero d
            · intro t
              by_cases his : i.val = s
              · have hieq : i = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext his
                subst hieq
                rw [(hB_in_ker t).2, QField.mul_zero]
              · have hilt : i.val < s := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) his
                have hMi : M i = M' ⟨i.val, hilt⟩ := congrArg M (Fin.ext rfl)
                rw [hMi, (hB_in_ker t).1 ⟨i.val, hilt⟩, QField.mul_zero]

/-- Any `s < N` homogeneous linear equations in `N` unknowns admit a nonzero solution. -/
theorem exists_nonzero_kernel_of_lt {s N : Nat} (hlt : s < N) (M : Fin s → KVec K N) :
    ∃ v : KVec K N, v ≠ kZero N ∧ ∀ i : Fin s, kdot (M i) v = 0 := by
  rcases kernel_basis s N M with ⟨d, B, hdim, hind, hker⟩
  have hd : 0 < d := by omega
  let i₀ : Fin d := ⟨0, hd⟩
  refine ⟨B i₀, ?_, ?_⟩
  · intro hzero
    have hc : kComb (fun i : Fin d => if i = i₀ then (1 : K) else 0) B = kZero N := by
      funext j
      unfold kComb
      have h : (fun i : Fin d => (if i = i₀ then (1 : K) else 0) * B i j) =
          (fun i : Fin d => if i = i₀ then B i₀ j else 0) := by
        funext i
        by_cases hi : i = i₀
        · subst hi; simp [QField.one_mul]
        · simp [hi, QField.zero_mul]
      rw [h, finSum_single, hzero]
    have h10 : (1 : K) = 0 := by
      have h := hind _ hc i₀
      simp at h
      exact h
    exact QField.zero_ne_one h10.symm
  · exact (hker (B i₀)).mpr ⟨fun i => if i = i₀ then 1 else 0, by
      funext j; unfold kComb
      have h : (fun i : Fin d => (if i = i₀ then (1 : K) else 0) * B i j) =
          (fun i : Fin d => if i = i₀ then B i₀ j else 0) := by
        funext i
        by_cases hi : i = i₀
        · subst hi; simp [QField.one_mul]
        · simp [hi, QField.zero_mul]
      rw [h, finSum_single]⟩

/-- **Dimension Bound (`r ≤ N`):** At most `N` vectors in `KVec K N` can be linearly independent. -/
theorem le_of_KLinearIndep {r N : Nat} {B : Fin r → KVec K N} (hind : KLinearIndep B) :
    r ≤ N := by
  by_cases hle : r ≤ N
  · exact hle
  · have hlt : N < r := by omega
    let M : Fin N → KVec K r := fun j i => B i j
    rcases exists_nonzero_kernel_of_lt hlt M with ⟨c, hcne, hker⟩
    have hcB : kComb c B = kZero N := by
      funext j
      unfold kComb kZero
      have hj := hker j
      dsimp only [kdot, M] at hj
      rw [← hj]
      exact finSum_congr (fun i => QField.mul_comm (c i) (B i j))
    have hall := hind c hcB
    exact False.elim (hcne (funext hall))

/-- **Steinitz Subspace Dimension Inequality (`r₁ ≤ r₂`):**
    If `r₁` linearly independent vectors lie in the span of `r₂` vectors, then `r₁ ≤ r₂`. -/
theorem dim_le_of_kSpan {r₁ r₂ N : Nat} {U : Fin r₁ → KVec K N} {W : Fin r₂ → KVec K N}
    (hind : KLinearIndep U) (hsub : ∀ i : Fin r₁, kSpan W (U i)) :
    r₁ ≤ r₂ := by
  let A : Fin r₁ → KVec K r₂ := fun i => Classical.choose (hsub i)
  have hA : ∀ i : Fin r₁, U i = kComb (A i) W := fun i => Classical.choose_spec (hsub i)
  have hindA : KLinearIndep A := by
    intro c hc
    apply hind c
    funext j
    unfold kComb
    have h1 : (fun i : Fin r₁ => c i * U i j) =
        (fun i : Fin r₁ => finSum (fun l : Fin r₂ => (c i * A i l) * W l j)) := by
      funext i
      rw [hA i]
      unfold kComb
      rw [← finSum_mul_left]
      exact finSum_congr (fun l => (QField.mul_assoc (c i) (A i l) (W l j)).symm)
    rw [h1, finSum_comm]
    have h2 : (fun l : Fin r₂ => finSum (fun i : Fin r₁ => (c i * A i l) * W l j)) =
        (fun _ : Fin r₂ => (0 : K)) := by
      funext l
      rw [finSum_mul_right]
      have hl := congrFun hc l
      unfold kComb kZero at hl
      rw [hl, QField.zero_mul]
    rw [h2, finSum_zero]
    rfl
  exact le_of_KLinearIndep hindA

def snocKVec {r N : Nat} (B : Fin r → KVec K N) (w : KVec K N) : Fin (r + 1) → KVec K N :=
  fun i => if h : i.val < r then B ⟨i.val, h⟩ else w

theorem snocKVec_KLinearIndep {r N : Nat} {B : Fin r → KVec K N} {w : KVec K N}
    (hind : KLinearIndep B) (hnot : ¬ kSpan B w) :
    KLinearIndep (snocKVec B w) := by
  intro c hc
  let c' : Fin r → K := fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  let clast : K := c ⟨r, Nat.lt_succ_self r⟩
  have hsplit : ∀ j : Fin N, kComb c' B j + clast * w j = 0 := by
    intro j
    have hj := congrFun hc j
    unfold kComb snocKVec kZero at hj
    simp only [finSum, Nat.lt_irrefl, ↓reduceDIte] at hj
    have hinit : finSum (fun i : Fin r =>
        c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ *
        (if h : i.val < r then B ⟨i.val, h⟩ else w) j) = kComb c' B j := by
      apply finSum_congr
      intro i
      dsimp only [c']
      rw [dif_pos i.isLt]
    rw [hinit] at hj
    exact hj
  have hclast : clast = 0 := by
    by_cases h0 : clast = 0
    · exact h0
    · apply False.elim (hnot ⟨fun i => -(clast⁻¹ * c' i), ?_⟩)
      funext j
      unfold kComb
      have h1 : finSum (fun i : Fin r => -(clast⁻¹ * c' i) * B i j) =
          -(clast⁻¹ * kComb c' B j) := by
        have hcongr : (fun i : Fin r => -(clast⁻¹ * c' i) * B i j) =
            (fun i : Fin r => -((clast⁻¹) * (c' i * B i j))) := by
          funext i
          rw [QField.neg_mul, QField.mul_assoc]
        rw [hcongr, finSum_neg, finSum_mul_left]
        rfl
      rw [h1]
      have h2 : kComb c' B j = -(clast * w j) := by
        apply QField.add_right_cancel (a := clast * w j)
        rw [hsplit j, QField.neg_add_cancel]
      rw [h2, QField.mul_neg, QField.neg_neg, ← QField.mul_assoc,
          QField.inv_mul_cancel h0, QField.one_mul]
  have hc'0 : kComb c' B = kZero N := by
    funext j
    have hj := hsplit j
    rw [hclast, QField.zero_mul, QField.add_zero] at hj
    exact hj
  have hall' := hind c' hc'0
  intro i
  by_cases hi : i.val < r
  · exact hall' ⟨i.val, hi⟩
  · have hieq : i = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by dsimp only; have hlt := i.isLt; omega)
    subst hieq
    exact hclast

/-- **Full-Rank Exact Kernel & Right-Inverse Theorem:**
    If `M : Fin s → KVec K r` has linearly independent rows (`KLinearIndep M`), then `s ≤ r`,
    `M` possesses an explicit right-inverse `R : Fin s → KVec K r` (`M_i · R_j = δ_{i,j}`),
    and `ker(M)` has a linearly independent basis `B : Fin (r - s) → KVec K r` of exact size `r - s`. -/
theorem full_rank_kernel_and_right_inverse (s r : Nat) (M : Fin s → KVec K r)
    (hindM : KLinearIndep M) :
    ∃ (_ : s ≤ r) (R : Fin s → KVec K r) (B : Fin (r - s) → KVec K r),
      (∀ i j : Fin s, kdot (M i) (R j) = if i = j then 1 else 0) ∧
      KLinearIndep B ∧
      (∀ c : Fin r → K, (∀ i : Fin s, kdot (M i) c = 0) ↔ kSpan B c) := by
  induction s with
  | zero =>
    refine ⟨Nat.zero_le r, fun i => Fin.elim0 i, fun i : Fin (r - 0) => kStdBasis ⟨i.val, i.isLt⟩,
            fun i => Fin.elim0 i, ?_, ?_⟩
    · exact stdBasis_KLinearIndep r
    · intro c
      constructor
      · intro _; exact ⟨c, (kComb_stdBasis c).symm⟩
      · intro _ i; exact Fin.elim0 i
  | succ s ih =>
    let M' : Fin s → KVec K r := fun i => M ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let rowLast : KVec K r := M ⟨s, Nat.lt_succ_self s⟩
    have hindM' : KLinearIndep M' := by
      intro α hα
      let α_ext : Fin (s + 1) → K := fun i => if h : i.val < s then α ⟨i.val, h⟩ else 0
      have hext : kComb α_ext M = kZero r := by
        funext j
        have hj := congrFun hα j
        dsimp only [kComb, α_ext, M'] at hj ⊢
        simp only [finSum, Nat.lt_irrefl, ↓reduceDIte, QField.zero_mul, QField.add_zero]
        have hcongr : finSum (fun i : Fin s =>
            (if h : i.val < s then α ⟨i.val, h⟩ else 0) * M ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j) =
            finSum (fun i : Fin s => α i * M ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j) := by
          apply finSum_congr
          intro i; simp [i.isLt]
        rw [hcongr]
        exact hj
      intro i
      have h0 := hindM α_ext hext ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      simp [α_ext, i.isLt] at h0
      exact h0
    rcases ih M' hindM' with ⟨hle₀, R₀, B₀, hR₀, hindB₀, hker₀⟩
    let a : Fin (r - s) → K := fun l => kdot rowLast (B₀ l)
    -- Show `∃ p, a p ≠ 0`, otherwise `rowLast ∈ span(M')`, contradicting `hindM`!
    have hex : ∃ p : Fin (r - s), a p ≠ 0 := by
      match decExistsFin (r - s) (fun p => a p ≠ 0) with
      | isTrue h => exact h
      | isFalse hno =>
        have hall : ∀ l : Fin (r - s), a l = 0 := by
          intro l
          by_cases hl : a l = 0
          · exact hl
          · exact False.elim (hno ⟨l, hl⟩)
        -- Every vector `c` decomposes into `c - ∑_{j < s} (M'_j · c) R₀_j ∈ ker(M')`
        let β : Fin s → K := fun j => kdot rowLast (R₀ j)
        let α_dep : Fin (s + 1) → K := fun i =>
          if h : i.val < s then -(β ⟨i.val, h⟩) else 1
        have hdep : kComb α_dep M = kZero r := by
          funext q
          let eq_q : KVec K r := kStdBasis q
          let proj_q : KVec K r := kSub eq_q (kComb (fun j => kdot (M' j) eq_q) R₀)
          have hproj_ker : ∀ i : Fin s, kdot (M' i) proj_q = 0 := by
            intro i
            unfold proj_q
            rw [kdot_sub_right, kdot_kComb_right]
            have h1 : finSum (fun j : Fin s => kdot (M' j) eq_q * kdot (M' i) (R₀ j)) =
                finSum (fun j : Fin s => if j = i then kdot (M' i) eq_q else 0) := by
              apply finSum_congr
              intro j
              rw [hR₀ i j]
              by_cases hij : i = j
              · subst hij; simp [QField.mul_one]
              · have hji : j ≠ i := fun h => hij h.symm
                simp [hij, hji, QField.mul_zero]
            rw [h1, finSum_single, QField.sub_self]
          rcases (hker₀ proj_q).mp hproj_ker with ⟨γ, hγ⟩
          have hlast0 : kdot rowLast proj_q = 0 := by
            rw [hγ, kdot_kComb_right]
            rw [finSum_congr (g := fun _ => 0)]
            · exact finSum_zero (r - s)
            · intro l
              change γ l * a l = 0
              rw [hall l, QField.mul_zero]
          unfold proj_q at hlast0
          rw [kdot_sub_right, kdot_stdBasis_right, kdot_kComb_right] at hlast0
          have h2 : finSum (fun j : Fin s => kdot (M' j) eq_q * kdot rowLast (R₀ j)) =
              finSum (fun j : Fin s => β j * M' j q) := by
            apply finSum_congr
            intro j
            rw [kdot_stdBasis_right, QField.mul_comm]
          rw [h2] at hlast0
          -- `rowLast q - ∑_j β_j M'_j q = 0`
          unfold kComb α_dep kZero
          simp only [finSum, Nat.lt_irrefl, ↓reduceDIte, QField.one_mul]
          have h3 : finSum (fun i : Fin s =>
              (if h : i.val < s then -(β ⟨i.val, h⟩) else 1) * M ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ q) =
              -(finSum (fun j : Fin s => β j * M' j q)) := by
            rw [← finSum_neg]
            apply finSum_congr
            intro j
            simp [j.isLt, M', QField.neg_mul]
          rw [h3, QField.add_comm, ← QField.sub_eq_add_neg]
          exact hlast0
        have h10 : (1 : K) = 0 := by
          have h := hindM α_dep hdep ⟨s, Nat.lt_succ_self s⟩
          simp [α_dep] at h
          exact h
        exact False.elim (QField.zero_ne_one h10.symm)
    rcases hex with ⟨p, hap⟩
    have hle₁ : s + 1 ≤ r := by have hp := p.isLt; omega
    have hdiff : r - s = (r - (s + 1)) + 1 := by omega
    let p' : Fin ((r - (s + 1)) + 1) := Fin.cast hdiff p
    let B₀' : Fin ((r - (s + 1)) + 1) → KVec K r := fun l => B₀ (Fin.cast hdiff.symm l)
    let a' : Fin ((r - (s + 1)) + 1) → K := fun l => kdot rowLast (B₀' l)
    have hap' : a' p' ≠ 0 := by
      have heq : a' p' = a p := congrArg (fun idx => kdot rowLast (B₀ idx)) (Fin.ext rfl)
      rw [heq]; exact hap
    have hB₀'_ind : KLinearIndep B₀' := by
      intro c hc l
      let c_orig : Fin (r - s) → K := fun idx => c (Fin.cast hdiff idx)
      have hc_orig : kComb c_orig B₀ = kZero r := by
        funext j
        have hj := congrFun hc j
        dsimp only [kComb, B₀', c_orig] at hj ⊢
        rw [← hj, ← finSum_cast hdiff.symm (fun l : Fin (r - s) => c (Fin.cast hdiff l) * B₀ l j)]
        apply finSum_congr
        intro idx
        apply congrArg (fun x => x * B₀ (Fin.cast hdiff.symm idx) j)
        exact congrArg c (Fin.ext rfl)
      have h0 := hindB₀ c_orig hc_orig (Fin.cast hdiff.symm l)
      dsimp only [c_orig] at h0
      have hcast_id : Fin.cast hdiff (Fin.cast hdiff.symm l) = l := Fin.ext rfl
      rw [hcast_id] at h0
      exact h0
    have hker₀' : ∀ c : Fin r → K, (∀ i : Fin s, kdot (M' i) c = 0) ↔ kSpan B₀' c := by
      intro c
      rw [hker₀ c]
      constructor
      · rintro ⟨γ, rfl⟩
        refine ⟨fun l => γ (Fin.cast hdiff.symm l), ?_⟩
        funext j
        dsimp only [kComb, B₀']
        exact (finSum_cast hdiff.symm (fun idx : Fin (r - s) => γ idx * B₀ idx j)).symm
      · rintro ⟨γ, rfl⟩
        refine ⟨fun l => γ (Fin.cast hdiff l), ?_⟩
        funext j
        dsimp only [kComb, B₀']
        rw [← finSum_cast hdiff.symm (fun idx : Fin (r - s) => γ (Fin.cast hdiff idx) * B₀ idx j)]
        apply finSum_congr
        intro l
        apply congrArg (fun x => x * B₀ (Fin.cast hdiff.symm l) j)
        exact congrArg γ (Fin.ext rfl)
    -- Construct right-inverse `R : Fin (s + 1) → KVec K r`
    let Rs : KVec K r := kSmul (a' p')⁻¹ (B₀' p')
    let R : Fin (s + 1) → KVec K r := fun j =>
      if hj : j.val < s then
        kSub (R₀ ⟨j.val, hj⟩) (kSmul (kdot rowLast (R₀ ⟨j.val, hj⟩)) Rs)
      else
        Rs
    -- Construct reduced kernel basis `B : Fin (r - (s + 1)) → KVec K r`
    let B : Fin (r - (s + 1)) → KVec K r := fun t =>
      kSub (B₀' (skipFin p' t)) (kSmul (a' (skipFin p' t) * (a' p')⁻¹) (B₀' p'))
    have hBp'_ker : ∀ i : Fin s, kdot (M' i) (B₀' p') = 0 := by
      exact (hker₀' (B₀' p')).mpr ⟨fun l => if l = p' then 1 else 0, by
        funext j; unfold kComb
        have h : (fun l => (if l = p' then (1 : K) else 0) * B₀' l j) =
            (fun l => if l = p' then B₀' p' j else 0) := by
          funext l
          by_cases hl : l = p'
          · subst hl; simp [QField.one_mul]
          · simp [hl, QField.zero_mul]
        rw [h, finSum_single]⟩
    have hRs_M' : ∀ i : Fin s, kdot (M' i) Rs = 0 := by
      intro i
      unfold Rs
      rw [kdot_smul_right, hBp'_ker i, QField.mul_zero]
    have hRs_last : kdot rowLast Rs = 1 := by
      unfold Rs
      rw [kdot_smul_right]
      exact QField.inv_mul_cancel hap'
    refine ⟨hle₁, R, B, ?_, ?_, ?_⟩
    · -- Right-inverse orthogonality `kdot (M i) (R j) = δ_{i, j}`
      intro i j
      by_cases hi : i.val < s
      · have hMi : M i = M' ⟨i.val, hi⟩ := congrArg M (Fin.ext rfl)
        rw [hMi]
        by_cases hj : j.val < s
        · simp only [R, hj, ↓reduceDIte]
          rw [kdot_sub_right, kdot_smul_right, hRs_M' ⟨i.val, hi⟩, QField.mul_zero, QField.sub_zero,
              hR₀ ⟨i.val, hi⟩ ⟨j.val, hj⟩]
          by_cases hij : i.val = j.val
          · have h1 : (⟨i.val, hi⟩ : Fin s) = ⟨j.val, hj⟩ := Fin.ext hij
            have h2 : i = j := Fin.ext hij
            rw [if_pos h1, if_pos h2]
          · have h1 : (⟨i.val, hi⟩ : Fin s) ≠ ⟨j.val, hj⟩ := by
              intro h; have hv := congrArg Fin.val h; exact hij hv
            have h2 : i ≠ j := by
              intro h; have hv := congrArg Fin.val h; exact hij hv
            rw [if_neg h1, if_neg h2]
        · have hjeq : j = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext (by dsimp only; have hlt := j.isLt; omega)
          subst hjeq
          have hij : i ≠ ⟨s, Nat.lt_succ_self s⟩ := fun h => Nat.ne_of_lt hi (congrArg Fin.val h)
          simp only [R, Nat.lt_irrefl, ↓reduceDIte, if_neg hij]
          exact hRs_M' ⟨i.val, hi⟩
      · have hieq : i = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext (by dsimp only; have hlt := i.isLt; omega)
        subst hieq
        by_cases hj : j.val < s
        · have hij : (⟨s, Nat.lt_succ_self s⟩ : Fin (s + 1)) ≠ j :=
            fun h => Nat.ne_of_lt hj (congrArg Fin.val h).symm
          simp only [R, hj, ↓reduceDIte, if_neg hij]
          change kdot rowLast (kSub (R₀ ⟨j.val, hj⟩) (kSmul (kdot rowLast (R₀ ⟨j.val, hj⟩)) Rs)) = 0
          rw [kdot_sub_right, kdot_smul_right, hRs_last, QField.mul_one, QField.sub_self]
        · have hjeq : j = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext (by dsimp only; have hlt := j.isLt; omega)
          subst hjeq
          simp only [R, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]
          exact hRs_last
    · -- Linear independence of `B`
      intro γ hγ
      let d := r - (s + 1)
      let c : Fin (d + 1) → K := fun l =>
        if hlp : l = p' then
          -(finSum (fun t : Fin d => γ t * (a' (skipFin p' t) * (a' p')⁻¹)))
        else
          γ (predFin p' l hlp)
      have hcB₀' : kComb c B₀' = kZero r := by
        funext q
        unfold kComb
        rw [finSum_extract_at p']
        have hcp : c p' = -(finSum (fun t : Fin d => γ t * (a' (skipFin p' t) * (a' p')⁻¹))) := by
          simp [c]
        have hcskip : ∀ t : Fin d, c (skipFin p' t) = γ t := by
          intro t; simp only [c, skipFin_ne p' t, ↓reduceDIte, predFin_skipFin]
        have hq := congrFun hγ q
        unfold kComb B kSub kSmul kZero at hq
        rw [hcp, QField.neg_mul, ← finSum_mul_right, ← finSum_neg, QField.add_comm, ← finSum_add]
        have hcongr : (fun t : Fin d =>
            c (skipFin p' t) * B₀' (skipFin p' t) q +
            -(γ t * (a' (skipFin p' t) * (a' p')⁻¹) * B₀' p' q)) =
            (fun t : Fin d =>
            γ t * (B₀' (skipFin p' t) q - (a' (skipFin p' t) * (a' p')⁻¹) * B₀' p' q)) := by
          funext t
          rw [hcskip t, QField.mul_sub, QField.sub_eq_add_neg, QField.mul_assoc]
        rw [hcongr]
        exact hq
      intro t
      have h0 := hB₀'_ind c hcB₀' (skipFin p' t)
      simp only [c, skipFin_ne p' t, ↓reduceDIte, predFin_skipFin] at h0
      exact h0
    · -- Kernel equivalence `ker(M) ↔ kSpan B`
      intro v
      let d := r - (s + 1)
      constructor
      · intro hv
        rcases (hker₀' v).mp (fun i => hv ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with ⟨c, rfl⟩
        have hlast : kdot rowLast (kComb c B₀') = 0 := hv ⟨s, Nat.lt_succ_self s⟩
        rw [kdot_kComb_right, finSum_extract_at p'] at hlast
        have hcp : c p' = -(finSum (fun t : Fin d => c (skipFin p' t) * (a' (skipFin p' t) * (a' p')⁻¹))) := by
          have h1 : c p' * a' p' = -(finSum (fun t : Fin d => c (skipFin p' t) * a' (skipFin p' t))) := by
            apply QField.add_right_cancel (a := finSum (fun t : Fin d => c (skipFin p' t) * a' (skipFin p' t)))
            rw [hlast, QField.neg_add_cancel]
          have h2 : (c p' * a' p') * (a' p')⁻¹ =
              -(finSum (fun t : Fin d => c (skipFin p' t) * a' (skipFin p' t))) * (a' p')⁻¹ :=
            congrArg (fun x => x * (a' p')⁻¹) h1
          rw [QField.mul_assoc, QField.mul_inv_cancel _ hap', QField.mul_one,
              QField.neg_mul, ← finSum_mul_right] at h2
          rw [h2]
          apply congrArg Neg.neg
          exact finSum_congr (fun t => QField.mul_assoc _ _ _)
        refine ⟨fun t => c (skipFin p' t), ?_⟩
        funext q
        unfold kComb B kSub kSmul
        rw [finSum_extract_at p', hcp, QField.neg_mul, ← finSum_mul_right, ← finSum_neg,
            QField.add_comm, ← finSum_add]
        apply finSum_congr
        intro t
        rw [QField.mul_sub, QField.sub_eq_add_neg, QField.mul_assoc]
      · rintro ⟨γ, rfl⟩ i
        have hB_in_ker : ∀ t : Fin d, (∀ i' : Fin s, kdot (M' i') (B t) = 0) ∧ kdot rowLast (B t) = 0 := by
          intro t
          constructor
          · intro i'
            have h1 : kdot (M' i') (B₀' (skipFin p' t)) = 0 :=
              (hker₀' _).mpr ⟨fun l => if l = skipFin p' t then 1 else 0, by
                funext q; unfold kComb
                have h : (fun l => (if l = skipFin p' t then (1 : K) else 0) * B₀' l q) =
                    (fun l => if l = skipFin p' t then B₀' (skipFin p' t) q else 0) := by
                  funext l
                  by_cases hl : l = skipFin p' t
                  · subst hl; simp [QField.one_mul]
                  · simp [hl, QField.zero_mul]
                rw [h, finSum_single]⟩ i'
            unfold B
            rw [kdot_sub_right, kdot_smul_right, h1, hBp'_ker i', QField.mul_zero, QField.sub_zero]
          · unfold B
            rw [kdot_sub_right, kdot_smul_right]
            change a' (skipFin p' t) - (a' (skipFin p' t) * (a' p')⁻¹) * a' p' = 0
            rw [QField.mul_assoc, QField.inv_mul_cancel hap', QField.mul_one, QField.sub_self]
        rw [kdot_kComb_right]
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero d
        · intro t
          by_cases his : i.val = s
          · have hieq : i = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext his
            subst hieq
            rw [(hB_in_ker t).2, QField.mul_zero]
          · have hilt : i.val < s := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) his
            have hMi : M i = M' ⟨i.val, hilt⟩ := congrArg M (Fin.ext rfl)
            rw [hMi, (hB_in_ker t).1 ⟨i.val, hilt⟩, QField.mul_zero]

end LinearAlgebra

/-! ## 2. Trace-Symplectic Coordinate Bridge & Explicit Riesz Representation -/

section TraceSympBridge

variable {K F : Type} [QField K] [QField F] [tf : TraceField K F]

theorem linearIndepSymp_iff_KLinearIndep {r n : Nat} (H : Fin r → SympVec F n) :
    LinearIndepSymp K H ↔ KLinearIndep (fun i => sympToCoords K (H i)) := by
  constructor
  · intro hind c hc
    apply hind c
    rw [← sympOfCoords_toCoords (K := K) (linCombSymp c H)]
    have hcoords : sympToCoords K (linCombSymp c H) = sympToCoords K (0 : SympVec F n) := by
      funext idx
      rw [sympToCoords_linComb, sympToCoords_zero]
      exact congrFun hc idx
    rw [hcoords, sympOfCoords_toCoords]
  · intro hind c hc
    apply hind c
    funext idx
    have h : sympToCoords K (linCombSymp c H) idx = sympToCoords K (0 : SympVec F n) idx :=
      congrArg (fun v => sympToCoords K v idx) hc
    rw [sympToCoords_linComb, sympToCoords_zero] at h
    exact h

theorem stabSubspace_iff_kSpan {r n : Nat} (H : Fin r → SympVec F n) (v : SympVec F n) :
    stabSubspace K H v ↔ kSpan (fun i => sympToCoords K (H i)) (sympToCoords K v) := by
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    funext idx
    exact sympToCoords_linComb c H idx
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [← sympOfCoords_toCoords (K := K) v, hc]
    have h : kComb c (fun i => sympToCoords K (H i)) = sympToCoords K (linCombSymp c H) := by
      funext idx
      exact (sympToCoords_linComb c H idx).symm
    rw [h, sympOfCoords_toCoords]

/-- Explicit coordinate vector of the linear functional `v ↦ ⟨u, v⟩_ts` on `KVec K (2 * deg * n)`. -/
def traceSympDualVec {n : Nat} (u : SympVec F n) : KVec K (2 * tf.deg * n) :=
  fun idx => traceSympForm (K := K) u (sympOfCoords K (kStdBasis idx))

theorem sympOfCoords_linComb {N_r n : Nat} (c : Fin N_r → K)
    (B : Fin N_r → KVec K (2 * tf.deg * n)) :
    sympOfCoords K (F := F) (kComb c B) = linCombSymp c (fun i => sympOfCoords K (B i)) := by
  rw [← sympOfCoords_toCoords (K := K) (linCombSymp c (fun i => sympOfCoords K (B i)))]
  apply congrArg (sympOfCoords K)
  funext idx
  rw [sympToCoords_linComb]
  unfold kComb
  exact finSum_congr (fun i => congrArg (fun x => c i * x) (toCoords_sympOfCoords (B i) idx).symm)

theorem traceSympForm_eq_kdot {n : Nat} (u v : SympVec F n) :
    traceSympForm (K := K) u v = kdot (traceSympDualVec (K := K) u) (sympToCoords K v) := by
  conv => lhs; rw [← sympOfCoords_toCoords (K := K) v, ← kComb_stdBasis (sympToCoords K v)]
  rw [sympOfCoords_linComb, traceSympForm_skew, traceSympForm_linComb_left, ← finSum_neg]
  unfold kdot traceSympDualVec
  apply finSum_congr
  intro idx
  rw [traceSympForm_skew (sympOfCoords K (kStdBasis idx)) u, QField.mul_neg, QField.neg_neg,
      QField.mul_comm]

/-- Explicit Riesz inverse on a single qudit (`n = 1`): given `ℓ : KVec K (2 * deg)`,
    constructs `b : SympVec F 1` such that `∀ y : SympVec F 1, ⟨y, b⟩_ts = kdot ℓ (sympToCoords K y)`. -/
def fromTraceSympFunctional1 (ℓ : KVec K (2 * tf.deg * 1)) : SympVec F 1 :=
  ⟨fun _ => -(finSum (fun d : Fin tf.deg =>
      tf.smulK (ℓ ⟨tf.deg + d.val, by have _ := d.isLt; omega⟩) (tf.dualBasis d))),
   fun _ => finSum (fun d : Fin tf.deg =>
      tf.smulK (ℓ ⟨d.val, by have _ := d.isLt; omega⟩) (tf.dualBasis d))⟩

theorem trace_mul_dualComb (x : F) (α : Fin tf.deg → K) :
    tf.trace (x * finSum (fun d : Fin tf.deg => tf.smulK (α d) (tf.dualBasis d))) =
    finSum (fun d : Fin tf.deg => tf.coords x d * α d) := by
  conv => lhs; rw [← tf.basis_sum x]
  have hprod : finSum (fun i : Fin tf.deg => tf.smulK (tf.coords x i) (tf.basis i)) *
      finSum (fun d : Fin tf.deg => tf.smulK (α d) (tf.dualBasis d)) =
      finSum (fun i : Fin tf.deg =>
        finSum (fun d : Fin tf.deg =>
          tf.smulK (tf.coords x i * α d) (tf.basis i * tf.dualBasis d))) := by
    rw [← finSum_mul_right]
    apply finSum_congr
    intro i
    rw [← finSum_mul_left]
    apply finSum_congr
    intro d
    calc tf.smulK (tf.coords x i) (tf.basis i) * tf.smulK (α d) (tf.dualBasis d)
      _ = tf.smulK (tf.coords x i) (tf.basis i * tf.smulK (α d) (tf.dualBasis d)) := tf.smul_mul_left _ _ _
      _ = tf.smulK (tf.coords x i) (tf.smulK (α d) (tf.dualBasis d) * tf.basis i) := by
          rw [QField.mul_comm (tf.basis i)]
      _ = tf.smulK (tf.coords x i) (tf.smulK (α d) (tf.dualBasis d * tf.basis i)) := by
          rw [tf.smul_mul_left]
      _ = tf.smulK (tf.coords x i * α d) (tf.dualBasis d * tf.basis i) := (tf.mul_smul _ _ _).symm
      _ = tf.smulK (tf.coords x i * α d) (tf.basis i * tf.dualBasis d) := by
          rw [QField.mul_comm (tf.dualBasis d)]
  rw [hprod, TraceField.trace_finSum]
  apply finSum_congr
  intro i
  rw [TraceField.trace_finSum]
  have hrow : (fun d : Fin tf.deg =>
      tf.trace (tf.smulK (tf.coords x i * α d) (tf.basis i * tf.dualBasis d))) =
      (fun d : Fin tf.deg => if d = i then tf.coords x i * α i else 0) := by
    funext d
    rw [tf.trace_smul, tf.trace_dual i d]
    by_cases hid : i = d
    · subst hid; simp [QField.mul_one]
    · have hdi : d ≠ i := fun h => hid h.symm
      simp [hid, hdi, QField.mul_zero]
  rw [hrow, finSum_single]

theorem finSum_split_2deg (g : Fin (2 * tf.deg * 1) → K) :
    finSum g =
    finSum (fun d : Fin tf.deg => g ⟨d.val, by have hd := d.isLt; omega⟩) +
    finSum (fun d : Fin tf.deg => g ⟨tf.deg + d.val, by have hd := d.isLt; omega⟩) := by
  have heq : tf.deg + tf.deg = 2 * tf.deg * 1 := by omega
  rw [← finSum_cast heq g, finSum_add_split tf.deg tf.deg]
  rfl

theorem traceSympForm_fromFunctional1 (ℓ : KVec K (2 * tf.deg * 1)) (y : SympVec F 1) :
    traceSympForm (K := K) y (fromTraceSympFunctional1 (K := K) ℓ) =
    kdot ℓ (sympToCoords K y) := by
  let zero1 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
  unfold traceSympForm sympForm fromTraceSympFunctional1
  simp only [finSum]
  rw [QField.zero_add, QField.mul_neg, QField.sub_eq_add_neg, QField.neg_neg, tf.trace_add,
      trace_mul_dualComb, trace_mul_dualComb]
  unfold kdot
  rw [finSum_split_2deg]
  apply congrArg₂ HAdd.hAdd
  · apply finSum_congr
    intro d
    rw [QField.mul_comm (tf.coords (y.x ⟨0, Nat.zero_lt_one⟩) d)]
    apply congrArg (fun t => ℓ ⟨d.val, _⟩ * t)
    unfold sympToCoords
    have hd2 : d.val < 2 * tf.deg := by have hd := d.isLt; omega
    have hdiv : d.val / (2 * tf.deg) = 0 := Nat.div_eq_of_lt hd2
    have hmod : d.val % (2 * tf.deg) = d.val := Nat.mod_eq_of_lt hd2
    have hmod2 : d.val % tf.deg = d.val := Nat.mod_eq_of_lt d.isLt
    simp only [hdiv, hmod, d.isLt, ↓reduceIte, hmod2]
  · apply finSum_congr
    intro d
    rw [QField.mul_comm (tf.coords (y.z ⟨0, Nat.zero_lt_one⟩) d)]
    apply congrArg (fun t => ℓ ⟨tf.deg + d.val, _⟩ * t)
    unfold sympToCoords
    have hd2 : tf.deg + d.val < 2 * tf.deg := by have hd := d.isLt; omega
    have hdiv : (tf.deg + d.val) / (2 * tf.deg) = 0 := Nat.div_eq_of_lt hd2
    have hmod : (tf.deg + d.val) % (2 * tf.deg) = tf.deg + d.val := Nat.mod_eq_of_lt hd2
    have hnot : ¬ (tf.deg + d.val < tf.deg) := by omega
    have hmod2 : (tf.deg + d.val) % tf.deg = d.val := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt d.isLt]
    simp only [hdiv, hmod, hnot, ↓reduceIte, hmod2]

end TraceSympBridge

/-! ## 3. Formal Proofs of Stabilizer Propagation & Coupling Theorems -/

section PropagationTheorems

variable {K F : Type} [QField K] [QField F] [tf : TraceField K F]

def snocSymp {r n : Nat} (H : Fin r → SympVec F n) (w : SympVec F n) :
    Fin (r + 1) → SympVec F n :=
  fun i => if h : i.val < r then H ⟨i.val, h⟩ else w

/-- Single isotropic extension step: if `r < deg * n`, any `r`-row isotropic independent
    generator matrix `H` extends by one vector `w ∈ C^{⊥_ts} \ C` to an `(r + 1)`-row
    isotropic independent generator matrix `snocSymp H w` with `C ⊂ C'` and `(C')^{⊥_ts} ⊂ C^{⊥_ts}`. -/
theorem extend_isotropic_one_step {r n : Nat} (hr : r < tf.deg * n)
    (H : Fin r → SympVec F n) (hgen : IsStabilizerGen K H) :
    ∃ w : SympVec F n,
      stabDual K H w ∧
      ¬ stabSubspace K H w ∧
      IsStabilizerGen K (snocSymp H w) ∧
      (∀ u, stabSubspace K H u → stabSubspace K (snocSymp H w) u) ∧
      (∀ v, stabDual K (snocSymp H w) v → stabDual K H v) := by
  let M : Fin r → KVec K (2 * tf.deg * n) := fun i => traceSympDualVec (K := K) (H i)
  rcases kernel_basis r (2 * tf.deg * n) M with ⟨d, B, hdim, hindB, hker⟩
  have hdr : r < d := by
    have hmul : 2 * tf.deg * n = 2 * (tf.deg * n) := Nat.mul_assoc 2 tf.deg n
    omega
  -- Not all `B l` can lie in `kSpan (sympToCoords H)`, else `d ≤ r` by `dim_le_of_kSpan`!
  have hex : ∃ l : Fin d, ¬ kSpan (fun i => sympToCoords K (H i)) (B l) := by
    by_cases h : ∃ l : Fin d, ¬ kSpan (fun i => sympToCoords K (H i)) (B l)
    · exact h
    · have hall : ∀ l : Fin d, kSpan (fun i => sympToCoords K (H i)) (B l) := by
        intro l
        by_cases hl : kSpan (fun i => sympToCoords K (H i)) (B l)
        · exact hl
        · exact False.elim (h ⟨l, hl⟩)
      have hle : d ≤ r := dim_le_of_kSpan hindB hall
      omega
  rcases hex with ⟨l, hnotSpan⟩
  let w : SympVec F n := sympOfCoords K (B l)
  have hw_coords : sympToCoords K w = B l := funext (toCoords_sympOfCoords (B l))
  have hw_dual : stabDual K H w := by
    intro i
    rw [traceSympForm_eq_kdot, hw_coords]
    exact (hker (B l)).mpr ⟨fun t => if t = l then 1 else 0, by
      funext idx; unfold kComb
      have h : (fun t : Fin d => (if t = l then (1 : K) else 0) * B t idx) =
          (fun t : Fin d => if t = l then B l idx else 0) := by
        funext t
        by_cases ht : t = l
        · subst ht; simp [QField.one_mul]
        · simp [ht, QField.zero_mul]
      rw [h, finSum_single]⟩ i
  have hw_not_sub : ¬ stabSubspace K H w := by
    intro hsub
    rw [stabSubspace_iff_kSpan, hw_coords] at hsub
    exact hnotSpan hsub
  refine ⟨w, hw_dual, hw_not_sub, ?_, ?_, ?_⟩
  · constructor
    · rw [linearIndepSymp_iff_KLinearIndep]
      have hsnoc : (fun i : Fin (r + 1) => sympToCoords K (snocSymp H w i)) =
          snocKVec (fun i => sympToCoords K (H i)) (sympToCoords K w) := by
        funext i
        unfold snocSymp snocKVec
        split <;> rfl
      rw [hsnoc]
      apply snocKVec_KLinearIndep
      · exact (linearIndepSymp_iff_KLinearIndep H).mp hgen.1
      · rw [hw_coords]; exact hnotSpan
    · intro i j
      unfold snocSymp
      by_cases hi : i.val < r
      · by_cases hj : j.val < r
        · simp only [hi, hj, ↓reduceDIte]
          exact hgen.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩
        · simp only [hi, hj, ↓reduceDIte]
          exact hw_dual ⟨i.val, hi⟩
      · by_cases hj : j.val < r
        · simp only [hi, hj, ↓reduceDIte]
          rw [traceSympForm_skew, hw_dual ⟨j.val, hj⟩, QField.neg_zero]
        · simp only [hi, hj, ↓reduceDIte]
          exact traceSympForm_self w
  · rintro u ⟨c, rfl⟩
    refine ⟨fun i => if h : i.val < r then c ⟨i.val, h⟩ else 0, ?_⟩
    apply SympVec.ext <;> intro q <;> simp only [linCombSymp, finSum, snocSymp, Nat.lt_irrefl, ↓reduceDIte,
                                                 tf.zero_smul, QField.add_zero]
    · symm; apply finSum_congr; intro i; simp [i.isLt]
    · symm; apply finSum_congr; intro i; simp [i.isLt]
  · intro v hv i
    have h := hv ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    unfold snocSymp at h
    simpa [i.isLt] using h

def castRows {r₁ r₂ n : Nat} (heq : r₁ = r₂) (H : Fin r₁ → SympVec F n) : Fin r₂ → SympVec F n :=
  fun i => H (Fin.cast heq.symm i)

theorem castRows_gen {r₁ r₂ n : Nat} (heq : r₁ = r₂) {H : Fin r₁ → SympVec F n}
    (hgen : IsStabilizerGen K H) : IsStabilizerGen K (castRows heq H) := by
  subst heq; exact hgen

theorem castRows_sub {r₁ r₂ n : Nat} (heq : r₁ = r₂) (H : Fin r₁ → SympVec F n) (u : SympVec F n) :
    stabSubspace K (castRows heq H) u ↔ stabSubspace K H u := by
  subst heq; exact Iff.rfl

theorem castRows_dual {r₁ r₂ n : Nat} (heq : r₁ = r₂) (H : Fin r₁ → SympVec F n) (v : SympVec F n) :
    stabDual K (castRows heq H) v ↔ stabDual K H v := by
  subst heq; exact Iff.rfl

/-- Iterated `steps`-step isotropic extension (`0 ≤ steps ≤ deg`). -/
theorem extend_isotropic_steps : ∀ (steps : Nat) {r n : Nat},
    r + steps ≤ tf.deg * n →
    (H : Fin r → SympVec F n) →
    IsStabilizerGen K H →
    ∃ H' : Fin (r + steps) → SympVec F n,
      IsStabilizerGen K H' ∧
      (∀ u, stabSubspace K H u → stabSubspace K H' u) ∧
      (∀ v, stabDual K H' v → stabDual K H v)
  | 0, r, n, _, H, hgen => ⟨H, hgen, fun _ h => h, fun _ h => h⟩
  | steps + 1, r, n, hbound, H, hgen => by
    have hr : r < tf.deg * n := by omega
    rcases extend_isotropic_one_step hr H hgen with ⟨w, _, _, hgen1, hsub1, hdual1⟩
    have hbound1 : (r + 1) + steps ≤ tf.deg * n := by omega
    rcases extend_isotropic_steps steps hbound1 (snocSymp H w) hgen1 with ⟨H'', hgen'', hsub'', hdual''⟩
    have hcast : (r + 1) + steps = r + (steps + 1) := by omega
    refine ⟨castRows hcast H'', castRows_gen hcast hgen'', ?_, ?_⟩
    · intro u hu; exact (castRows_sub hcast H'' u).mpr (hsub'' u (hsub1 u hu))
    · intro v hv; exact hdual1 v (hdual'' v ((castRows_dual hcast H'' v).mp hv))

/-- **Theorem 1A (General Subcode Propagation Rule, `k ≥ 2`):**
    Every general (pure or impure/degenerate) `[[n, k, ≥ d]]_q` additive stabilizer code with
    `k ≥ 2` contains an `[[n, k - 1, ≥ d]]_q` additive stabilizer subcode. -/
theorem subcode_propagation_general {n k d : Nat} (hk : 2 ≤ k)
    (H : Fin (tf.deg * (n - k)) → SympVec F n)
    (hcode : IsStabilizerCode K F n k d H) :
    ∃ H' : Fin (tf.deg * (n - (k - 1))) → SympVec F n,
      IsStabilizerCode K F n (k - 1) d H' := by
  rcases hcode with ⟨hkn, hgen, hdist⟩
  have hdim_eq : tf.deg * (n - k) + tf.deg = tf.deg * (n - (k - 1)) := by
    have hnk : n - (k - 1) = (n - k) + 1 := by omega
    rw [hnk, Nat.mul_add, Nat.mul_one]
  have hbound : tf.deg * (n - k) + tf.deg ≤ tf.deg * n := by
    rw [hdim_eq]
    exact Nat.mul_le_mul_left tf.deg (by omega)
  rcases extend_isotropic_steps (K := K) tf.deg hbound H hgen with ⟨H_raw, hgen_raw, hsub_raw, hdual_raw⟩
  let H' : Fin (tf.deg * (n - (k - 1))) → SympVec F n := castRows hdim_eq H_raw
  refine ⟨H', by omega, castRows_gen hdim_eq hgen_raw, ?_⟩
  intro v hv
  have hk1 : k - 1 ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  unfold IsNontrivialLogical at hv
  simp only [hk1, ↓reduceIte] at hv
  apply hdist v
  unfold IsNontrivialLogical
  simp only [hk0, ↓reduceIte]
  refine ⟨hdual_raw v ((castRows_dual hdim_eq H_raw v).mp hv.1), ?_⟩
  intro hsubH
  exact hv.2 ((castRows_sub hdim_eq H_raw v).mpr (hsub_raw v hsubH))

/-- **Theorem 1B (Pure Subcode Propagation Rule, `k ≥ 1`):**
    Every pure `[[n, k, ≥ d]]_q` additive stabilizer code with `k ≥ 1` yields a pure
    `[[n, k - 1, ≥ d]]_q` additive stabilizer subcode (including `k = 1 → k = 0`). -/
theorem subcode_propagation_pure {n k d : Nat} (hk : 1 ≤ k)
    (H : Fin (tf.deg * (n - k)) → SympVec F n)
    (hpure : IsPureStabilizerCode K F n k d H) :
    ∃ H' : Fin (tf.deg * (n - (k - 1))) → SympVec F n,
      IsPureStabilizerCode K F n (k - 1) d H' ∧
      IsStabilizerCode K F n (k - 1) d H' := by
  rcases hpure with ⟨hkn, hgen, hdist⟩
  have hdim_eq : tf.deg * (n - k) + tf.deg = tf.deg * (n - (k - 1)) := by
    have hnk : n - (k - 1) = (n - k) + 1 := by omega
    rw [hnk, Nat.mul_add, Nat.mul_one]
  have hbound : tf.deg * (n - k) + tf.deg ≤ tf.deg * n := by
    rw [hdim_eq]
    exact Nat.mul_le_mul_left tf.deg (by omega)
  rcases extend_isotropic_steps (K := K) tf.deg hbound H hgen with ⟨H_raw, hgen_raw, _, hdual_raw⟩
  let H' : Fin (tf.deg * (n - (k - 1))) → SympVec F n := castRows hdim_eq H_raw
  have hpure' : IsPureStabilizerCode K F n (k - 1) d H' := by
    refine ⟨by omega, castRows_gen hdim_eq hgen_raw, ?_⟩
    intro v hdual' hne
    exact hdist v (hdual_raw v ((castRows_dual hdim_eq H_raw v).mp hdual')) hne
  exact ⟨H', hpure', pure_implies_stabilizerCode hpure'⟩

/-- **Theorem 1 (Unified Subcode Propagation Rule):**
    `[[n, k, d]]_q → [[n, k - 1, ≥ d]]_q` whenever `(k ≥ 1 ∧ pure)` or `(k ≥ 2 ∧ general)`. -/
theorem subcode_propagation {n k d : Nat}
    (H : Fin (tf.deg * (n - k)) → SympVec F n)
    (hyp : (1 ≤ k ∧ IsPureStabilizerCode K F n k d H) ∨
           (2 ≤ k ∧ IsStabilizerCode K F n k d H)) :
    ∃ H' : Fin (tf.deg * (n - (k - 1))) → SympVec F n,
      IsStabilizerCode K F n (k - 1) d H' := by
  rcases hyp with ⟨hk1, hpure⟩ | ⟨hk2, hgen⟩
  · rcases subcode_propagation_pure hk1 H hpure with ⟨H', _, hcode'⟩
    exact ⟨H', hcode'⟩
  · exact subcode_propagation_general hk2 H hgen

/-! ### Theorem 2: Lengthening Propagation (`[[n, k, d]]_q → [[n + 1, k, ≥ d]]_q` for `k ≥ 1`) -/

def padZeroLast {n : Nat} (u : SympVec F n) : SympVec F (n + 1) :=
  ⟨fun q => if h : q.val < n then u.x ⟨q.val, h⟩ else 0,
   fun q => if h : q.val < n then u.z ⟨q.val, h⟩ else 0⟩

def pureZLast (n : Nat) (b : F) : SympVec F (n + 1) :=
  ⟨fun _ => 0,
   fun q => if q.val = n then b else 0⟩

def truncLast {n : Nat} (v : SympVec F (n + 1)) : SympVec F n :=
  ⟨fun q => v.x ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩,
   fun q => v.z ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩⟩

theorem sympWeight_truncLast_le {n : Nat} (v : SympVec F (n + 1)) :
    sympWeight (truncLast v) ≤ sympWeight v := by
  change sympWeight (truncLast v) ≤
         sympWeight (truncLast v) + coordWeight (v.x ⟨n, Nat.lt_succ_self n⟩) (v.z ⟨n, Nat.lt_succ_self n⟩)
  omega

/-- **Theorem 2 (Lengthening Propagation Rule, `k ≥ 1`):**
    Appending an ancilla qudit stabilized by all `Z`-operators on coordinate `n` maps any
    `[[n, k, ≥ d]]_q` code (`k ≥ 1`) to an `[[n + 1, k, ≥ d]]_q` code. -/
theorem lengthening_propagation {n k d : Nat} (hk : 1 ≤ k)
    (H : Fin (tf.deg * (n - k)) → SympVec F n)
    (hcode : IsStabilizerCode K F n k d H) :
    ∃ H' : Fin (tf.deg * (n + 1 - k)) → SympVec F (n + 1),
      IsStabilizerCode K F (n + 1) k d H' := by
  rcases hcode with ⟨hkn, ⟨hind, hiso⟩, hdist⟩
  let r := tf.deg * (n - k)
  have hdim_eq : r + tf.deg = tf.deg * (n + 1 - k) := by
    have hnk : n + 1 - k = (n - k) + 1 := by omega
    rw [hnk, Nat.mul_add, Nat.mul_one]
  let H_raw : Fin (r + tf.deg) → SympVec F (n + 1) := fun i =>
    if h : i.val < r then
      padZeroLast (H ⟨i.val, h⟩)
    else
      pureZLast n (tf.dualBasis ⟨i.val - r, by have _ := i.isLt; omega⟩)
  -- Helper: split `linCombSymp c H_raw` into `padZeroLast` + `pureZLast`!
  have hcomb_split : ∀ (c : Fin (r + tf.deg) → K),
      let c₁ : Fin r → K := fun i => c ⟨i.val, by omega⟩
      let c₂ : Fin tf.deg → K := fun a => c ⟨r + a.val, by omega⟩
      linCombSymp c H_raw =
      padZeroLast (linCombSymp c₁ H) +
      pureZLast n (finSum (fun a : Fin tf.deg => tf.smulK (c₂ a) (tf.dualBasis a))) := by
    intro c
    -- Split sum of length `r + tf.deg`
    have split_F : ∀ (g : Fin (r + tf.deg) → F),
        finSum g =
        finSum (fun i : Fin r => g ⟨i.val, by have hi := i.isLt; omega⟩) +
        finSum (fun a : Fin tf.deg => g ⟨r + a.val, by have ha := a.isLt; omega⟩) :=
      finSum_add_split r tf.deg
    apply SympVec.ext <;> intro q
    · change finSum (fun i : Fin (r + tf.deg) => tf.smulK (c i) ((H_raw i).x q)) =
             (padZeroLast (linCombSymp (fun i : Fin r => c ⟨i.val, by omega⟩) H)).x q +
             (pureZLast n (finSum (fun a : Fin tf.deg => tf.smulK (c ⟨r + a.val, by omega⟩) (tf.dualBasis a)))).x q
      rw [split_F]
      have hz2 : finSum (fun a : Fin tf.deg => tf.smulK (c ⟨r + a.val, by omega⟩) ((H_raw ⟨r + a.val, by omega⟩).x q)) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero tf.deg
        · intro a
          have hnot : ¬ (r + a.val < r) := by omega
          simp [H_raw, hnot, pureZLast, tf.smul_zero]
      rw [hz2]
      unfold pureZLast padZeroLast linCombSymp
      dsimp only
      by_cases hq : q.val < n
      · simp only [hq, ↓reduceDIte]
        apply congrArg₂ HAdd.hAdd _ rfl
        apply finSum_congr
        intro i
        simp [H_raw, i.isLt, padZeroLast, hq]
      · simp only [hq, ↓reduceDIte]
        rw [finSum_congr (g := fun _ => 0)]
        · rw [finSum_zero]
        · intro i; simp [H_raw, i.isLt, padZeroLast, hq, tf.smul_zero]
    · change finSum (fun i : Fin (r + tf.deg) => tf.smulK (c i) ((H_raw i).z q)) =
             (padZeroLast (linCombSymp (fun i : Fin r => c ⟨i.val, by omega⟩) H)).z q +
             (pureZLast n (finSum (fun a : Fin tf.deg => tf.smulK (c ⟨r + a.val, by omega⟩) (tf.dualBasis a)))).z q
      rw [split_F]
      unfold padZeroLast pureZLast linCombSymp
      dsimp only
      by_cases hq : q.val < n
      · have hne : q.val ≠ n := Nat.ne_of_lt hq
        simp only [hq, ↓reduceDIte, hne, ↓reduceIte]
        apply congrArg₂ HAdd.hAdd
        · apply finSum_congr
          intro i; simp [H_raw, i.isLt, padZeroLast, hq]
        · rw [finSum_congr (g := fun _ => 0)]
          · exact finSum_zero tf.deg
          · intro a
            have hnot : ¬ (r + a.val < r) := by omega
            simp [H_raw, hnot, pureZLast, hne, tf.smul_zero]
      · have hqn : q.val = n := by have _ := q.isLt; omega
        simp only [hq, ↓reduceDIte, hqn, ↓reduceIte]
        apply congrArg₂ HAdd.hAdd
        · rw [finSum_congr (g := fun _ => (0 : F))]
          · simp only [Nat.lt_irrefl, ↓reduceDIte]; exact finSum_zero (K := F) r
          · intro i; simp [H_raw, i.isLt, padZeroLast, hq, tf.smul_zero]
        · apply finSum_congr
          intro a
          have hnot : ¬ (r + a.val < r) := by omega
          have hsub_a : (r + a.val) - r = a.val := by omega
          simp only [H_raw, hnot, ↓reduceDIte, pureZLast, hqn, ↓reduceIte]
          apply congrArg (tf.smulK _)
          apply congrArg tf.dualBasis
          exact Fin.ext hsub_a
  have hpad_form : ∀ (u : SympVec F n) (v : SympVec F (n + 1)),
      traceSympForm (K := K) (padZeroLast u) v = traceSympForm (K := K) u (truncLast v) := by
    intro u v
    unfold traceSympForm sympForm
    simp only [finSum]
    have hlast : (padZeroLast u).x ⟨n, Nat.lt_succ_self n⟩ * v.z ⟨n, Nat.lt_succ_self n⟩ -
                 (padZeroLast u).z ⟨n, Nat.lt_succ_self n⟩ * v.x ⟨n, Nat.lt_succ_self n⟩ = 0 := by
      simp [padZeroLast, QField.zero_mul, QField.sub_self]
    rw [hlast, QField.add_zero]
    apply congrArg tf.trace
    apply finSum_congr
    intro i
    simp [padZeroLast, i.isLt, truncLast]
  have hpureZ_form : ∀ (b : F) (v : SympVec F (n + 1)),
      traceSympForm (K := K) (pureZLast n b) v = -(tf.trace (b * v.x ⟨n, Nat.lt_succ_self n⟩)) := by
    intro b v
    unfold traceSympForm sympForm
    simp only [finSum]
    have hinit : finSum (fun i : Fin n =>
        (pureZLast n b).x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ * v.z ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ -
        (pureZLast n b).z ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ * v.x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 0 := by
      rw [finSum_congr (g := fun _ => 0)]
      · exact finSum_zero n
      · intro i
        have hne : i.val ≠ n := Nat.ne_of_lt i.isLt
        simp [pureZLast, hne, QField.zero_mul, QField.sub_self]
    rw [hinit, QField.zero_add]
    simp only [pureZLast, ↓reduceIte, QField.zero_mul, QField.zero_sub, tf.trace_neg]
  -- Dual basis is also linearly independent over `K`!
  have hdualBasis_ind : ∀ (α : Fin tf.deg → K),
      finSum (fun a : Fin tf.deg => tf.smulK (α a) (tf.dualBasis a)) = 0 → ∀ a, α a = 0 := by
    intro α hα a
    have htr : tf.trace (tf.basis a * finSum (fun b : Fin tf.deg => tf.smulK (α b) (tf.dualBasis b))) =
               tf.trace (tf.basis a * (0 : F)) :=
      congrArg (fun z => tf.trace (tf.basis a * z)) hα
    rw [QField.mul_zero, tf.trace_zero, trace_mul_dualComb] at htr
    have hrow : (fun d : Fin tf.deg => tf.coords (tf.basis a) d * α d) =
        (fun d : Fin tf.deg => if d = a then α a else 0) := by
      funext d
      have hcb : tf.coords (tf.basis a) d = if d = a then 1 else 0 := by
        have h1 := tf.coords_basis (fun i => if i = a then (1 : K) else 0) d
        have hsum : finSum (fun i : Fin tf.deg => tf.smulK (if i = a then (1 : K) else 0) (tf.basis i)) =
            tf.basis a := by
          have hcongr : (fun i : Fin tf.deg => tf.smulK (if i = a then (1 : K) else 0) (tf.basis i)) =
              (fun i : Fin tf.deg => if i = a then tf.basis a else 0) := by
            funext i
            by_cases hi : i = a
            · subst hi; simp [tf.one_smul]
            · simp [hi, tf.zero_smul]
          rw [hcongr, finSum_single]
        rw [hsum] at h1
        exact h1
      rw [hcb]
      by_cases hd : d = a
      · subst hd; simp [QField.one_mul]
      · simp [hd, QField.zero_mul]
    rw [hrow, finSum_single] at htr
    exact htr
  -- Dual basis spans `F` (`∀ z : F, ∃ α, z = ∑ α_a dualBasis_a`): `z = ∑ Tr(z · basis_a) dualBasis_a`!
  have hdualBasis_span : ∀ (z : F),
      z = finSum (fun a : Fin tf.deg => tf.smulK (tf.trace (z * tf.basis a)) (tf.dualBasis a)) := by
    intro z
    apply QField.eq_of_sub_eq_zero
    let diff := z - finSum (fun a : Fin tf.deg => tf.smulK (tf.trace (z * tf.basis a)) (tf.dualBasis a))
    -- If `∀ i, coords diff i = 0`, then `diff = 0` by `basis_sum`!
    -- Even better: test `trace (diff * dualBasis j) = coords diff j`!
    have hcoords0 : ∀ j : Fin tf.deg, tf.coords diff j = 0 := by
      -- Check `trace (basis i * diff) = 0` for all `i`, wait: expand `diff = ∑ coords(diff)_k basis_k`!
      have htr0 : ∀ i : Fin tf.deg, tf.trace (tf.basis i * diff) = 0 := by
        intro i
        unfold diff
        rw [QField.mul_sub, tf.trace_sub, trace_mul_dualComb]
        have hrow : (fun d : Fin tf.deg => tf.coords (tf.basis i) d * tf.trace (z * tf.basis d)) =
            (fun d : Fin tf.deg => if d = i then tf.trace (z * tf.basis i) else 0) := by
          funext d
          have hcb : tf.coords (tf.basis i) d = if d = i then 1 else 0 := by
            have h1 := tf.coords_basis (fun l => if l = i then (1 : K) else 0) d
            have hsum : finSum (fun l : Fin tf.deg => tf.smulK (if l = i then (1 : K) else 0) (tf.basis l)) =
                tf.basis i := by
              have hc : (fun l : Fin tf.deg => tf.smulK (if l = i then (1 : K) else 0) (tf.basis l)) =
                  (fun l : Fin tf.deg => if l = i then tf.basis i else 0) := by
                funext l; by_cases hl : l = i <;> simp [hl, tf.one_smul, tf.zero_smul]
              rw [hc, finSum_single]
            rw [hsum] at h1; exact h1
          rw [hcb]
          by_cases hd : d = i
          · subst hd; simp [QField.one_mul]
          · simp [hd, QField.zero_mul]
        rw [hrow, finSum_single, QField.mul_comm (tf.basis i) z, QField.sub_self]
      -- Now `diff` is orthogonal under trace to every `basis i`, hence to all of `F`, in particular `dualBasis j`!
      intro j
      have hdualj : tf.trace (diff * tf.dualBasis j) = 0 := by
        conv => lhs; rw [QField.mul_comm, ← tf.basis_sum (tf.dualBasis j)]
        have hsum : finSum (fun i : Fin tf.deg => tf.smulK (tf.coords (tf.dualBasis j) i) (tf.basis i)) * diff =
            finSum (fun i : Fin tf.deg => tf.smulK (tf.coords (tf.dualBasis j) i) (tf.basis i * diff)) := by
          rw [← finSum_mul_right]
          exact finSum_congr (fun i => tf.smul_mul_left _ _ _)
        rw [hsum, TraceField.trace_finSum]
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero tf.deg
        · intro i; rw [tf.trace_smul, htr0 i, QField.mul_zero]
      -- Also `trace (diff * dualBasis j) = coords diff j`!
      have hcoordj : tf.trace (diff * tf.dualBasis j) = tf.coords diff j := by
        conv => lhs; rw [← tf.basis_sum diff]
        rw [← finSum_mul_right, TraceField.trace_finSum]
        have hrow : (fun i : Fin tf.deg => tf.trace (tf.smulK (tf.coords diff i) (tf.basis i) * tf.dualBasis j)) =
            (fun i : Fin tf.deg => if i = j then tf.coords diff j else 0) := by
          funext i
          rw [tf.smul_mul_left, tf.trace_smul, tf.trace_dual i j]
          by_cases hij : i = j
          · subst hij; simp [QField.mul_one]
          · simp [hij, QField.mul_zero]
        rw [hrow, finSum_single]
      rw [← hcoordj, hdualj]
    show diff = 0
    rw [← tf.basis_sum diff]
    rw [finSum_congr (g := fun _ => 0)]
    · exact finSum_zero tf.deg
    · intro i; rw [hcoords0 i, tf.zero_smul]
  have hgen_raw : IsStabilizerGen K H_raw := by
    constructor
    · -- Linear independence of `H_raw`
      intro c hc
      rw [hcomb_split c] at hc
      have htrunc : linCombSymp (fun i : Fin r => c ⟨i.val, by have hi := i.isLt; omega⟩) H = 0 := by
        apply SympVec.ext <;> intro q
        · have hx : ((padZeroLast (linCombSymp (fun i : Fin r => c ⟨i.val, by have hi := i.isLt; omega⟩) H)).x
              ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩) +
              ((pureZLast n (finSum (fun a : Fin tf.deg => tf.smulK (c ⟨r + a.val, by have ha := a.isLt; omega⟩) (tf.dualBasis a)))).x
              ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩) = 0 :=
            congrFun (congrArg SympVec.x hc) ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩
          simp [padZeroLast, pureZLast, q.isLt, QField.add_zero] at hx
          exact hx
        · have hz : ((padZeroLast (linCombSymp (fun i : Fin r => c ⟨i.val, by have hi := i.isLt; omega⟩) H)).z
              ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩) +
              ((pureZLast n (finSum (fun a : Fin tf.deg => tf.smulK (c ⟨r + a.val, by have ha := a.isLt; omega⟩) (tf.dualBasis a)))).z
              ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩) = 0 :=
            congrFun (congrArg SympVec.z hc) ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩
          have hne : q.val ≠ n := Nat.ne_of_lt q.isLt
          simp [padZeroLast, pureZLast, q.isLt, hne, QField.add_zero] at hz
          exact hz
      have hc₁ := hind _ htrunc
      have hlastZ : finSum (fun a : Fin tf.deg => tf.smulK (c ⟨r + a.val, by have ha := a.isLt; omega⟩) (tf.dualBasis a)) = 0 := by
        have hz : ((padZeroLast (linCombSymp (fun i : Fin r => c ⟨i.val, by have hi := i.isLt; omega⟩) H)).z
              ⟨n, Nat.lt_succ_self n⟩) +
              ((pureZLast n (finSum (fun a : Fin tf.deg => tf.smulK (c ⟨r + a.val, by have ha := a.isLt; omega⟩) (tf.dualBasis a)))).z
              ⟨n, Nat.lt_succ_self n⟩) = 0 :=
          congrFun (congrArg SympVec.z hc) ⟨n, Nat.lt_succ_self n⟩
        simp [padZeroLast, pureZLast, QField.zero_add] at hz
        exact hz
      have hc₂ := hdualBasis_ind _ hlastZ
      intro i
      by_cases hi : i.val < r
      · exact hc₁ ⟨i.val, hi⟩
      · have hilt := i.isLt
        have hia : i = ⟨r + (i.val - r), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hia]
        exact hc₂ ⟨i.val - r, by omega⟩
    · -- Trace-symplectic isotropy of `H_raw`
      intro i j
      unfold H_raw
      by_cases hi : i.val < r
      · by_cases hj : j.val < r
        · simp only [hi, hj, ↓reduceDIte]
          rw [hpad_form]
          have htr : truncLast (padZeroLast (H ⟨j.val, hj⟩)) = H ⟨j.val, hj⟩ := by
            apply SympVec.ext <;> intro q <;> simp [truncLast, padZeroLast, q.isLt]
          rw [htr]
          exact hiso ⟨i.val, hi⟩ ⟨j.val, hj⟩
        · simp only [hi, hj, ↓reduceDIte]
          rw [hpad_form]
          have htr : truncLast (pureZLast n (tf.dualBasis ⟨j.val - r, by have _ := j.isLt; omega⟩)) = 0 := by
            apply SympVec.ext <;> intro q
            · rfl
            · have hne : q.val ≠ n := Nat.ne_of_lt q.isLt
              simp [truncLast, pureZLast, hne]; rfl
          rw [htr, traceSympForm_zero_right]
      · by_cases hj : j.val < r
        · simp only [hi, hj, ↓reduceDIte]
          rw [hpureZ_form]
          have hx0 : (padZeroLast (H ⟨j.val, hj⟩)).x ⟨n, Nat.lt_succ_self n⟩ = 0 := by
            simp [padZeroLast]
          rw [hx0, QField.mul_zero, tf.trace_zero, QField.neg_zero]
        · simp only [hi, hj, ↓reduceDIte]
          rw [hpureZ_form]
          have hx0 : (pureZLast n (tf.dualBasis ⟨j.val - r, by have _ := j.isLt; omega⟩)).x ⟨n, Nat.lt_succ_self n⟩ = 0 := rfl
          rw [hx0, QField.mul_zero, tf.trace_zero, QField.neg_zero]
  let H' : Fin (tf.deg * (n + 1 - k)) → SympVec F (n + 1) := castRows hdim_eq H_raw
  refine ⟨H', by omega, castRows_gen hdim_eq hgen_raw, ?_⟩
  intro v hv
  have hk0 : k ≠ 0 := by omega
  unfold IsNontrivialLogical at hv
  simp only [hk0, ↓reduceIte] at hv
  have hv_dual_raw : stabDual K H_raw v := (castRows_dual hdim_eq H_raw v).mp hv.1
  have hv_notsub_raw : ¬ stabSubspace K H_raw v := fun hs => hv.2 ((castRows_sub hdim_eq H_raw v).mpr hs)
  -- 1. `truncLast v ∈ stabDual K H`
  have htrunc_dual : stabDual K H (truncLast v) := by
    intro i
    have hi := i.isLt
    have h := hv_dual_raw ⟨i.val, by omega⟩
    dsimp only [H_raw] at h
    rw [dif_pos hi, hpad_form] at h
    exact h
  -- 2. `v.x n = 0`!
  have hvxn : v.x ⟨n, Nat.lt_succ_self n⟩ = 0 := by
    let xn := v.x ⟨n, Nat.lt_succ_self n⟩
    have htr_all : ∀ a : Fin tf.deg, tf.trace (tf.dualBasis a * xn) = 0 := by
      intro a
      have ha := a.isLt
      have h := hv_dual_raw ⟨r + a.val, by omega⟩
      have hnot : ¬ (r + a.val < r) := by omega
      have hsub_a : (r + a.val) - r = a.val := by omega
      dsimp only [H_raw] at h
      rw [dif_neg hnot, hpureZ_form] at h
      have heq_a : (⟨r + a.val - r, by omega⟩ : Fin tf.deg) = a := Fin.ext hsub_a
      rw [heq_a] at h
      have hneg := congrArg Neg.neg h
      rw [QField.neg_neg, QField.neg_zero] at hneg
      exact hneg
    show xn = 0
    rw [← tf.basis_sum xn]
    rw [finSum_congr (g := fun _ => 0)]
    · exact finSum_zero tf.deg
    · intro i
      have hcoord : tf.coords xn i = tf.trace (xn * tf.dualBasis i) := by
        conv => rhs; rw [← tf.basis_sum xn]
        rw [← finSum_mul_right, TraceField.trace_finSum]
        have hrow : (fun l : Fin tf.deg => tf.trace (tf.smulK (tf.coords xn l) (tf.basis l) * tf.dualBasis i)) =
            (fun l : Fin tf.deg => if l = i then tf.coords xn i else 0) := by
          funext l
          rw [tf.smul_mul_left, tf.trace_smul, tf.trace_dual l i]
          by_cases hli : l = i
          · subst hli; simp [QField.mul_one]
          · simp [hli, QField.mul_zero]
        rw [hrow, finSum_single]
      rw [hcoord, QField.mul_comm xn (tf.dualBasis i), htr_all i, tf.zero_smul]
  -- 3. `truncLast v ∉ stabSubspace K H` (otherwise `v ∈ stabSubspace K H_raw`!)
  have htrunc_notsub : ¬ stabSubspace K H (truncLast v) := by
    rintro ⟨c₁, hc₁⟩
    apply hv_notsub_raw
    let zn := v.z ⟨n, Nat.lt_succ_self n⟩
    let c : Fin (r + tf.deg) → K := fun i =>
      if h : i.val < r then
        c₁ ⟨i.val, h⟩
      else
        tf.trace (zn * tf.basis ⟨i.val - r, by have _ := i.isLt; omega⟩)
    refine ⟨c, ?_⟩
    rw [hcomb_split c]
    have hc₁_eq : (fun i : Fin r => c ⟨i.val, by omega⟩) = c₁ := by
      funext i; simp [c, i.isLt]
    have hc₂_eq : (fun a : Fin tf.deg => c ⟨r + a.val, by omega⟩) =
        (fun a : Fin tf.deg => tf.trace (zn * tf.basis a)) := by
      funext a
      have hnot : ¬ (r + a.val < r) := by omega
      have hsub_a : (r + a.val) - r = a.val := by omega
      simp only [c, hnot, ↓reduceDIte]
      apply congrArg (fun idx => tf.trace (zn * tf.basis idx))
      exact Fin.ext hsub_a
    rw [hc₁_eq, ← hc₁, hc₂_eq, ← hdualBasis_span zn]
    apply SympVec.ext <;> intro q
    · change v.x q = (padZeroLast (truncLast v)).x q + (pureZLast n zn).x q
      by_cases hq : q.val < n
      · simp [padZeroLast, pureZLast, truncLast, hq, QField.add_zero]
      · have hqn : q = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; have hql := q.isLt; omega)
        subst hqn
        simp [padZeroLast, pureZLast, hvxn, QField.add_zero]
    · change v.z q = (padZeroLast (truncLast v)).z q + (pureZLast n zn).z q
      by_cases hq : q.val < n
      · have hne : q.val ≠ n := Nat.ne_of_lt hq
        simp [padZeroLast, pureZLast, truncLast, hq, hne, QField.add_zero]
      · have hqn : q = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; have hql := q.isLt; omega)
        subst hqn
        simp [padZeroLast, pureZLast, QField.zero_add, zn]
  have hw_trunc : d ≤ sympWeight (truncLast v) := by
    apply hdist (truncLast v)
    unfold IsNontrivialLogical
    simp [hk0, htrunc_dual, htrunc_notsub]
  exact Nat.le_trans hw_trunc (sympWeight_truncLast_le v)

end PropagationTheorems

/-! ### Theorem 3: Pure Puncturing Propagation (`[[n, k, d]]_q (pure, d ≥ 2) → [[n-1, k+1, ≥ d-1]]_q (pure)`) -/

def projAt {F : Type} {n : Nat} (p : Fin (n + 1)) (u : SympVec F (n + 1)) : SympVec F 1 :=
  ⟨fun _ => u.x p, fun _ => u.z p⟩

def punctureAt {F : Type} {n : Nat} (p : Fin (n + 1)) (u : SympVec F (n + 1)) : SympVec F n :=
  ⟨fun i => u.x (skipFin p i), fun i => u.z (skipFin p i)⟩

def spliceAt {F : Type} {n : Nat} (p : Fin (n + 1)) (u' : SympVec F n) (a : SympVec F 1) : SympVec F (n + 1) :=
  ⟨fun i => if h : i = p then a.x ⟨0, Nat.zero_lt_one⟩ else u'.x (predFin p i h),
   fun i => if h : i = p then a.z ⟨0, Nat.zero_lt_one⟩ else u'.z (predFin p i h)⟩

theorem spliceAt_puncture_proj {F : Type} {n : Nat} (p : Fin (n + 1)) (u : SympVec F (n + 1)) :
    spliceAt p (punctureAt p u) (projAt p u) = u := by
  apply SympVec.ext <;> intro i <;> unfold spliceAt punctureAt projAt <;> dsimp only
  · by_cases hi : i = p
    · subst hi; simp
    · simp [hi, skipFin_predFin]
  · by_cases hi : i = p
    · subst hi; simp
    · simp [hi, skipFin_predFin]

theorem punctureAt_spliceAt {F : Type} {n : Nat} (p : Fin (n + 1)) (u' : SympVec F n) (a : SympVec F 1) :
    punctureAt p (spliceAt p u' a) = u' := by
  apply SympVec.ext <;> intro t <;> unfold punctureAt spliceAt <;>
    simp [skipFin_ne p t, predFin_skipFin]

theorem projAt_spliceAt {F : Type} {n : Nat} (p : Fin (n + 1)) (u' : SympVec F n) (a : SympVec F 1) :
    projAt p (spliceAt p u' a) = a := by
  apply SympVec.ext <;> intro i
  · have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst hi; simp [projAt, spliceAt]
  · have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst hi; simp [projAt, spliceAt]

theorem finSumNat_extract_at : {d : Nat} → (p : Fin (d + 1)) → (f : Fin (d + 1) → Nat) →
    finSum f = f p + finSum (fun t : Fin d => f (skipFin p t))
  | 0, p, f => by
    have hp : p = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp p.isLt)
    subst hp; simp [finSum]
  | d + 1, p, f => by
    by_cases hp : p.val = d + 1
    · have hpeq : p = ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ := Fin.ext hp
      subst hpeq
      change finSum (fun t : Fin (d + 1) => f ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) +
             f ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ =
             f ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ +
             finSum (fun t : Fin (d + 1) => f (skipFin ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ t))
      rw [Nat.add_comm]
      apply congrArg (fun s => f ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ + s)
      apply congrArg finSum
      funext t; apply congrArg f; unfold skipFin; simp [t.isLt]
    · have hplt : p.val < d + 1 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ p.isLt) hp
      let p' : Fin (d + 1) := ⟨p.val, hplt⟩
      let f' : Fin (d + 1) → Nat := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have ih := finSumNat_extract_at p' f'
      change finSum f' + f ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ =
             f p + (finSum (fun t : Fin d => f (skipFin p ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩)) +
                    f (skipFin p ⟨d, Nat.lt_succ_self d⟩))
      rw [ih]
      have hfp : f' p' = f p := congrArg f (Fin.ext rfl)
      have hlast : skipFin p ⟨d, Nat.lt_succ_self d⟩ = ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ := by
        apply Fin.ext; unfold skipFin
        have hnot : ¬ (d < p.val) := by omega
        simp [hnot]
      have hsum : (fun t : Fin d => f' (skipFin p' t)) =
          (fun t : Fin d => f (skipFin p ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩)) := by
        funext t; apply congrArg f; apply Fin.ext
        by_cases ht : t.val < p.val <;> simp [skipFin, p', ht]
      rw [hfp, hlast, hsum, Nat.add_assoc]

section PuncturingTheorems

variable {K F : Type} [QField K] [QField F] [tf : TraceField K F]

theorem traceSympForm_spliceAt {n : Nat} (p : Fin (n + 1))
    (u' v' : SympVec F n) (a b : SympVec F 1) :
    traceSympForm (K := K) (spliceAt p u' a) (spliceAt p v' b) =
    traceSympForm (K := K) u' v' + traceSympForm (K := K) a b := by
  unfold traceSympForm sympForm
  rw [finSum_extract_at p, QField.add_comm (tf.trace _), ← tf.trace_add]
  apply congrArg tf.trace
  apply congrArg₂ HAdd.hAdd
  · simp [spliceAt, finSum, QField.zero_add]
  · apply finSum_congr
    intro t
    simp [spliceAt, skipFin_ne p t, predFin_skipFin]

theorem sympWeight_eq_finSumNat {m : Nat} (u : SympVec F m) :
    sympWeight u = finSum (fun i : Fin m => coordWeight (u.x i) (u.z i)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sympWeight, finSum]
    rw [ih]

theorem sympWeight_spliceAt {n : Nat} (p : Fin (n + 1)) (u' : SympVec F n) (a : SympVec F 1) :
    sympWeight (spliceAt p u' a) = sympWeight u' + sympWeight a := by
  rw [sympWeight_eq_finSumNat, finSumNat_extract_at p, Nat.add_comm]
  apply congrArg₂ HAdd.hAdd
  · rw [sympWeight_eq_finSumNat]
    apply congrArg finSum
    funext t
    simp [spliceAt, skipFin_ne p t, predFin_skipFin]
  · simp [sympWeight, spliceAt]

theorem sympWeight_1_le_one (a : SympVec F 1) : sympWeight a ≤ 1 := by
  simp only [sympWeight, coordWeight]
  split <;> omega

theorem projAt_linComb {r n : Nat} (p : Fin (n + 1)) (c : Fin r → K)
    (H : Fin r → SympVec F (n + 1)) :
    projAt p (linCombSymp c H) = linCombSymp c (fun j => projAt p (H j)) := by
  apply SympVec.ext <;> intro _ <;> rfl

theorem punctureAt_linComb {r n : Nat} (p : Fin (n + 1)) (c : Fin r → K)
    (H : Fin r → SympVec F (n + 1)) :
    punctureAt p (linCombSymp c H) = linCombSymp c (fun j => punctureAt p (H j)) := by
  apply SympVec.ext <;> intro _ <;> rfl

/-- **General Coordinate Pure Puncturing Theorem (`pure_puncturing_at`):**
    Puncturing a pure `[[n + 1, k, ≥ d]]_q` additive stabilizer code (`d ≥ 2`) at ANY coordinate
    `p : Fin (n + 1)` forces `k + 1 ≤ n` and produces a pure `[[n, k + 1, ≥ d - 1]]_q` code `H'`
    whose stabilizer subspace is explicitly `{ punctureAt p u | u ∈ C ∧ projAt p u = 0 }`. -/
theorem pure_puncturing_at {n k d : Nat} (hd : 2 ≤ d) (p : Fin (n + 1))
    (H : Fin (tf.deg * (n + 1 - k)) → SympVec F (n + 1))
    (hpure : IsPureStabilizerCode K F (n + 1) k d H) :
    ∃ (_ : k + 1 ≤ n) (H' : Fin (tf.deg * (n - (k + 1))) → SympVec F n),
      IsPureStabilizerCode K F n (k + 1) (d - 1) H' ∧
      (∀ u' : SympVec F n, stabSubspace K H' u' ↔
        ∃ u : SympVec F (n + 1), stabSubspace K H u ∧ projAt p u = 0 ∧ punctureAt p u = u') := by
  rcases hpure with ⟨hkn, ⟨hindH, hisoH⟩, hdist⟩
  let r := tf.deg * (n + 1 - k)
  let M : Fin (2 * tf.deg * 1) → KVec K r :=
    fun u j => sympToCoords K (projAt p (H j)) u
  -- 1. Prove `KLinearIndep M` from purity `d ≥ 2`!
  have hindM : KLinearIndep M := by
    intro α hα
    let b : SympVec F 1 := fromTraceSympFunctional1 (K := K) α
    let eb : SympVec F (n + 1) := spliceAt p 0 b
    have heb_dual : stabDual K H eb := by
      intro j
      have hsplit := spliceAt_puncture_proj p (H j)
      rw [← hsplit]
      unfold eb
      rw [traceSympForm_spliceAt, traceSympForm_zero_right, QField.zero_add,
          traceSympForm_fromFunctional1]
      have hj := congrFun hα j
      dsimp only [kComb, kZero, M] at hj
      unfold kdot
      rw [← hj]
    have heb_wt : sympWeight eb ≤ 1 := by
      unfold eb
      rw [sympWeight_spliceAt, (sympWeight_eq_zero_iff (0 : SympVec F n)).mpr rfl, Nat.zero_add]
      exact sympWeight_1_le_one b
    have heb0 : eb = 0 := by
      by_cases h0 : eb = 0
      · exact h0
      · have hge := hdist eb heb_dual h0
        omega
    have hb0 : b = 0 := by
      have h := congrArg (projAt p) heb0
      rw [projAt_spliceAt] at h
      exact h
    intro u
    let eu : SympVec F 1 := sympOfCoords K (kStdBasis u)
    have htr := traceSympForm_fromFunctional1 (K := K) α eu
    change traceSympForm (K := K) eu b = kdot α (sympToCoords K eu) at htr
    rw [hb0, traceSympForm_zero_right] at htr
    have hcoords : sympToCoords K eu = kStdBasis u := funext (toCoords_sympOfCoords (kStdBasis u))
    rw [hcoords, kdot_stdBasis_right] at htr
    exact htr.symm
  -- 2. Apply `full_rank_kernel_and_right_inverse` to `M`!
  rcases full_rank_kernel_and_right_inverse (2 * tf.deg * 1) r M hindM with
    ⟨hle_mr, R, B, hR, hindB, hkerM⟩
  have hkn' : k + 1 ≤ n := by
    -- `2 * deg ≤ deg * (n + 1 - k)` with `0 < deg` implies `2 ≤ n + 1 - k`!
    have hpos := tf.deg_pos
    have h2 : tf.deg * 2 ≤ tf.deg * (n + 1 - k) := by
      calc tf.deg * 2 = 2 * tf.deg * 1 := by omega
        _ ≤ r := hle_mr
    have h2le : 2 ≤ n + 1 - k := Nat.le_of_mul_le_mul_left h2 hpos
    omega
  have hdim_eq : r - (2 * tf.deg * 1) = tf.deg * (n - (k + 1)) := by
    have hsub : n + 1 - k = (n - (k + 1)) + 2 := by omega
    change tf.deg * (n + 1 - k) - (2 * tf.deg * 1) = tf.deg * (n - (k + 1))
    rw [hsub, Nat.mul_add]
    omega
  let H_raw : Fin (r - (2 * tf.deg * 1)) → SympVec F n :=
    fun t => punctureAt p (linCombSymp (B t) H)
  -- Helper: `c ∈ ker(M) ↔ projAt p (linCombSymp c H) = 0`!
  have hproj_ker : ∀ c : Fin r → K,
      projAt p (linCombSymp c H) = 0 ↔ (∀ u : Fin (2 * tf.deg * 1), kdot (M u) c = 0) := by
    intro c
    constructor
    · intro h0 u
      have hcu : sympToCoords K (projAt p (linCombSymp c H)) u = sympToCoords K (0 : SympVec F 1) u :=
        congrArg (fun z => sympToCoords K z u) h0
      rw [projAt_linComb (K := K), sympToCoords_linComb, sympToCoords_zero] at hcu
      dsimp only [kdot, M]
      rw [← hcu]
      exact finSum_congr (fun j => QField.mul_comm _ _)
    · intro hker
      rw [← sympOfCoords_toCoords (K := K) (projAt p (linCombSymp c H))]
      have hc0 : sympToCoords K (projAt p (linCombSymp c H)) = sympToCoords K (0 : SympVec F 1) := by
        funext u
        rw [projAt_linComb (K := K), sympToCoords_linComb, sympToCoords_zero]
        have hu := hker u
        dsimp only [kdot, M] at hu
        rw [← hu]
        exact finSum_congr (fun j => QField.mul_comm _ _)
      rw [hc0, sympOfCoords_toCoords]
  -- Helper: `linCombSymp γ H_raw = punctureAt p (linCombSymp (kComb γ B) H)`!
  have hcomb_Hraw : ∀ (d' : Nat) (γ : Fin d' → K) (B' : Fin d' → KVec K r),
      linCombSymp γ (fun t => punctureAt p (linCombSymp (B' t) H)) =
      punctureAt p (linCombSymp (kComb γ B') H) := by
    intro d' γ B'
    rw [← sympOfCoords_toCoords (K := K) (linCombSymp γ _),
        ← sympOfCoords_toCoords (K := K) (punctureAt p _)]
    apply congrArg (sympOfCoords K)
    funext idx
    rw [sympToCoords_linComb, punctureAt_linComb (K := K) p (kComb γ B') H, sympToCoords_linComb]
    unfold kComb
    have h1 : (fun j : Fin r => finSum (fun t : Fin d' => γ t * B' t j) *
        sympToCoords K (punctureAt p (H j)) idx) =
        (fun j : Fin r => finSum (fun t : Fin d' =>
          (γ t * B' t j) * sympToCoords K (punctureAt p (H j)) idx)) := by
      funext j; exact (finSum_mul_right _ _).symm
    rw [h1, finSum_comm]
    apply finSum_congr
    intro t
    rw [punctureAt_linComb (K := K) p (B' t) H, sympToCoords_linComb, ← finSum_mul_left]
    exact finSum_congr (fun j => (QField.mul_assoc _ _ _).symm)
  -- 3. Characterization of `stabSubspace K H_raw`:
  have hsub_char : ∀ u' : SympVec F n, stabSubspace K H_raw u' ↔
      ∃ u : SympVec F (n + 1), stabSubspace K H u ∧ projAt p u = 0 ∧ punctureAt p u = u' := by
    intro u'
    constructor
    · rintro ⟨γ, rfl⟩
      let u := linCombSymp (kComb γ B) H
      refine ⟨u, ⟨kComb γ B, rfl⟩, ?_, (hcomb_Hraw _ γ B).symm⟩
      exact (hproj_ker (kComb γ B)).mpr ((hkerM (kComb γ B)).mpr ⟨γ, rfl⟩)
    · rintro ⟨u, ⟨c, rfl⟩, hproj0, rfl⟩
      rcases (hkerM c).mp ((hproj_ker c).mp hproj0) with ⟨γ, hγ⟩
      refine ⟨γ, ?_⟩
      rw [hcomb_Hraw _ γ B, ← hγ]
  -- 4. Verify `IsStabilizerGen K H_raw`!
  have hgen_raw : IsStabilizerGen K H_raw := by
    constructor
    · intro γ hγ
      rw [hcomb_Hraw _ γ B] at hγ
      have hproj0 : projAt p (linCombSymp (kComb γ B) H) = 0 :=
        (hproj_ker (kComb γ B)).mpr ((hkerM (kComb γ B)).mpr ⟨γ, rfl⟩)
      have hall0 : linCombSymp (kComb γ B) H = 0 := by
        rw [← spliceAt_puncture_proj p (linCombSymp (kComb γ B) H), hγ, hproj0]
        apply SympVec.ext <;> intro i <;> simp [spliceAt] <;> split <;> rfl
      have hc0 : kComb γ B = kZero r := funext (hindH (kComb γ B) hall0)
      exact hindB γ hc0
    · intro t₁ t₂
      let u₁ := linCombSymp (B t₁) H
      let u₂ := linCombSymp (B t₂) H
      have hp1 : projAt p u₁ = 0 :=
        (hproj_ker (B t₁)).mpr ((hkerM (B t₁)).mpr ⟨fun l => if l = t₁ then 1 else 0, by
          funext j; unfold kComb
          have h : (fun l => (if l = t₁ then (1 : K) else 0) * B l j) =
              (fun l => if l = t₁ then B t₁ j else 0) := by
            funext l; by_cases hl : l = t₁ <;> simp [hl, QField.one_mul, QField.zero_mul]
          rw [h, finSum_single]⟩)
      have hp2 : projAt p u₂ = 0 :=
        (hproj_ker (B t₂)).mpr ((hkerM (B t₂)).mpr ⟨fun l => if l = t₂ then 1 else 0, by
          funext j; unfold kComb
          have h : (fun l => (if l = t₂ then (1 : K) else 0) * B l j) =
              (fun l => if l = t₂ then B t₂ j else 0) := by
            funext l; by_cases hl : l = t₂ <;> simp [hl, QField.one_mul, QField.zero_mul]
          rw [h, finSum_single]⟩)
      have hu12 : traceSympForm (K := K) u₁ u₂ = 0 :=
        stabDual_ortho_subspace ⟨B t₁, rfl⟩ (stabSubspace_subset_stabDual hisoH ⟨B t₂, rfl⟩)
      rw [← spliceAt_puncture_proj p u₁, ← spliceAt_puncture_proj p u₂,
          hp1, hp2, traceSympForm_spliceAt, traceSympForm_zero_left, QField.add_zero] at hu12
      exact hu12
  -- 5. Lift any nonzero `w' ∈ stabDual K H_raw` to `w = spliceAt p w' b ∈ stabDual K H` using `R`!
  have hpure_raw : ∀ w' : SympVec F n, stabDual K H_raw w' → w' ≠ 0 → d - 1 ≤ sympWeight w' := by
    intro w' hw'_dual hw'_ne
    let α : KVec K (2 * tf.deg * 1) :=
      fun u => -(traceSympForm (K := K) (punctureAt p (linCombSymp (R u) H)) w')
    let b : SympVec F 1 := fromTraceSympFunctional1 (K := K) α
    let w : SympVec F (n + 1) := spliceAt p w' b
    have hw_dual : stabDual K H w := by
      intro j
      let ej : KVec K r := kStdBasis j
      let c_ker : KVec K r := kSub ej (kComb (fun u => M u j) R)
      have hc_in_ker : ∀ u : Fin (2 * tf.deg * 1), kdot (M u) c_ker = 0 := by
        intro u
        unfold c_ker
        rw [kdot_sub_right, kdot_stdBasis_right, kdot_kComb_right]
        have hrow : (fun v : Fin (2 * tf.deg * 1) => M v j * kdot (M u) (R v)) =
            (fun v : Fin (2 * tf.deg * 1) => if v = u then M u j else 0) := by
          funext v
          rw [hR u v]
          by_cases huv : u = v
          · subst huv; simp [QField.mul_one]
          · have hvu : v ≠ u := fun h => huv h.symm
            simp [huv, hvu, QField.mul_zero]
        rw [hrow, finSum_single, QField.sub_self]
      rcases (hkerM c_ker).mp hc_in_ker with ⟨γ, hγ⟩
      -- Decompose `H j = linCombSymp c_ker H + ∑_u (M u j) · linCombSymp (R u) H`
      have hHj : H j = linCombSymp c_ker H +
          linCombSymp (fun u => M u j) (fun u => linCombSymp (R u) H) := by
        have h1 : linCombSymp (fun u => M u j) (fun u => linCombSymp (R u) H) =
            linCombSymp (kComb (fun u => M u j) R) H := by
          rw [← sympOfCoords_toCoords (K := K) (linCombSymp (fun u => M u j) _),
              ← sympOfCoords_toCoords (K := K) (linCombSymp (kComb _ _) H)]
          apply congrArg (sympOfCoords K)
          funext idx
          rw [sympToCoords_linComb, sympToCoords_linComb]
          unfold kComb
          have h2 : (fun q : Fin r => finSum (fun u => M u j * R u q) * sympToCoords K (H q) idx) =
              (fun q : Fin r => finSum (fun u => (M u j * R u q) * sympToCoords K (H q) idx)) := by
            funext q; exact (finSum_mul_right _ _).symm
          rw [h2, finSum_comm]
          apply finSum_congr
          intro u
          rw [sympToCoords_linComb, ← finSum_mul_left]
          exact finSum_congr (fun q => (QField.mul_assoc _ _ _).symm)
        rw [h1, ← linCombSymp_add]
        have hsum_c : (fun q : Fin r => c_ker q + kComb (fun u => M u j) R q) =
            (fun q : Fin r => if q = j then (1 : K) else 0) := by
          funext q
          dsimp only [c_ker, ej, kSub, kStdBasis]
          rw [QField.sub_eq_add_neg, QField.add_assoc, QField.neg_add_cancel, QField.add_zero]
        rw [hsum_c, linCombSymp_single]
      rw [hHj, traceSympForm_add_left]
      -- First piece (`c_ker ∈ ker(M)`): vanishes because `projAt = 0` and `punctureAt ∈ C'`!
      have hpiece1 : traceSympForm (K := K) (linCombSymp c_ker H) w = 0 := by
        rw [← spliceAt_puncture_proj p (linCombSymp c_ker H),
            (hproj_ker c_ker).mpr hc_in_ker]
        unfold w
        rw [traceSympForm_spliceAt, traceSympForm_zero_left, QField.add_zero]
        have hpunc : punctureAt p (linCombSymp c_ker H) = linCombSymp γ H_raw := by
          rw [hγ, ← hcomb_Hraw _ γ B]
        rw [hpunc]
        exact stabDual_ortho_subspace ⟨γ, rfl⟩ hw'_dual
      -- Second piece (`∑_u M_{u, j} · linCombSymp (R u) H`): cancels by definition of `α` and `b`!
      have hpiece2 : traceSympForm (K := K)
          (linCombSymp (fun u => M u j) (fun u => linCombSymp (R u) H)) w = 0 := by
        rw [traceSympForm_linComb_left]
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero (2 * tf.deg * 1)
        · intro u
          have hRu : traceSympForm (K := K) (linCombSymp (R u) H) w = 0 := by
            rw [← spliceAt_puncture_proj p (linCombSymp (R u) H)]
            unfold w
            rw [traceSympForm_spliceAt]
            change traceSympForm (K := K) (punctureAt p (linCombSymp (R u) H)) w' +
                   traceSympForm (K := K) (projAt p (linCombSymp (R u) H)) b = 0
            rw [traceSympForm_fromFunctional1]
            have hcoords_Ru : sympToCoords K (projAt p (linCombSymp (R u) H)) = kStdBasis u := by
              funext v
              rw [projAt_linComb (K := K), sympToCoords_linComb]
              have hv := hR v u
              dsimp only [kdot, M] at hv
              unfold kStdBasis
              rw [← hv]
              exact finSum_congr (fun q => QField.mul_comm _ _)
            rw [hcoords_Ru, kdot_stdBasis_right]
            exact QField.add_neg_cancel _
          rw [hRu, QField.mul_zero]
      rw [hpiece1, hpiece2, QField.add_zero]
    have hw_ne : w ≠ 0 := by
      intro hw0
      have h := congrArg (punctureAt p) hw0
      unfold w at h
      rw [punctureAt_spliceAt] at h
      exact hw'_ne h
    have hw_wt : d ≤ sympWeight w := hdist w hw_dual hw_ne
    have hsplit_wt : sympWeight w = sympWeight w' + sympWeight b := sympWeight_spliceAt p w' b
    have hb_wt : sympWeight b ≤ 1 := sympWeight_1_le_one b
    omega
  let H' : Fin (tf.deg * (n - (k + 1))) → SympVec F n := castRows hdim_eq H_raw
  refine ⟨hkn', H', ⟨hkn', castRows_gen hdim_eq hgen_raw, ?_⟩, ?_⟩
  · intro w' hw' hne
    exact hpure_raw w' ((castRows_dual hdim_eq H_raw w').mp hw') hne
  · intro u'
    rw [castRows_sub hdim_eq H_raw u']
    exact hsub_char u'

/-- **Theorem 3 (Pure Puncturing Propagation Rule):**
    `[[n, k, d]]_q (pure, n ≥ 1, d ≥ 2) → [[n - 1, k + 1, ≥ d - 1]]_q (pure)`. -/
theorem pure_puncturing_propagation {n k d : Nat} (hn : 1 ≤ n) (hd : 2 ≤ d)
    (H : Fin (tf.deg * (n - k)) → SympVec F n)
    (hpure : IsPureStabilizerCode K F n k d H) :
    ∃ H' : Fin (tf.deg * ((n - 1) - (k + 1))) → SympVec F (n - 1),
      IsPureStabilizerCode K F (n - 1) (k + 1) (d - 1) H' ∧
      IsStabilizerCode K F (n - 1) (k + 1) (d - 1) H' := by
  match n with
  | 0 => omega
  | m + 1 =>
    rcases pure_puncturing_at hd ⟨m, Nat.lt_succ_self m⟩ H hpure with ⟨_, H', hpure', _⟩
    exact ⟨H', hpure', pure_implies_stabilizerCode hpure'⟩

end PuncturingTheorems

/-! ## 4. The Shortening Coupling Theorem (`¬∃ [[23, 1, 9]]_2 (Type II) → ¬∃ [[24, 0, 10]]_2 (Type II)`) -/

/-- Any nonzero symplectic vector `v ≠ 0` on `n + 1` qudits has at least one active coordinate `p`
    where `sympWeight (projAt p v) = 1`. -/
theorem exists_active_coord {F : Type} [QField F] {n : Nat} {v : SympVec F (n + 1)} (hne : v ≠ 0) :
    ∃ p : Fin (n + 1), sympWeight (projAt p v) = 1 := by
  by_cases hex : ∃ p : Fin (n + 1), ¬ (v.x p = 0 ∧ v.z p = 0)
  · rcases hex with ⟨p, hp⟩
    refine ⟨p, ?_⟩
    simp [projAt, sympWeight, coordWeight, hp]
  · apply False.elim (hne (SympVec.ext (fun p => ?_) (fun p => ?_)))
    · by_cases hxp : v.x p = 0
      · exact hxp
      · exact False.elim (hex ⟨p, fun h => hxp h.1⟩)
    · by_cases hzp : v.z p = 0
      · exact hzp
      · exact False.elim (hex ⟨p, fun h => hzp h.2⟩)

/-- **Theorem 4A (Shortening Coupling Theorem — Pure Type II `≥ 9` Form):**
    `¬∃ [[23, 1, ≥ 9]]_2 (pure, Type II) → ¬∃ [[24, 0, ≥ 10]]_2 (Type II)`. -/
theorem shortening_coupling_theorem
    (hno23 : ¬ ∃ H23 : Fin (1 * (23 - 1)) → SympVec (Fp 2) 23,
      IsPureStabilizerCode (Fp 2) (Fp 2) 23 1 9 H23 ∧ IsTypeIIBinary H23) :
    ¬ ∃ H24 : Fin (1 * (24 - 0)) → SympVec (Fp 2) 24,
      IsStabilizerCode (Fp 2) (Fp 2) 24 0 10 H24 ∧ IsTypeIIBinary H24 := by
  rintro ⟨H24, hcode24, htypeII24⟩
  have hpure24 : IsPureStabilizerCode (Fp 2) (Fp 2) 24 0 10 H24 :=
    selfDual_stabilizerCode_isPure hcode24
  let p₀ : Fin 24 := ⟨23, by decide⟩
  rcases pure_puncturing_at (K := Fp 2) (F := Fp 2) (by decide : 2 ≤ 10) p₀ H24 hpure24 with
    ⟨_, H23, hpure23, hsub23⟩
  apply hno23
  refine ⟨H23, hpure23, ?_⟩
  intro u' hu'
  rcases (hsub23 u').mp hu' with ⟨u, hu_sub, hu_proj0, rfl⟩
  have heven_u : sympWeight u % 2 = 0 := htypeII24 u hu_sub
  have hwt_eq : sympWeight u = sympWeight (punctureAt p₀ u) := by
    conv => lhs; rw [← spliceAt_puncture_proj p₀ u]
    rw [sympWeight_spliceAt, hu_proj0, (sympWeight_eq_zero_iff (0 : SympVec (Fp 2) 1)).mpr rfl, Nat.add_zero]
  rw [← hwt_eq]
  exact heven_u

/-- **Theorem 4B (Shortening Coupling Theorem — General Type II `[[23, 1, ≥ 9]]_2` Form):**
    `¬∃ [[23, 1, ≥ 9]]_2 (Type II) → ¬∃ [[24, 0, ≥ 10]]_2 (Type II)`. -/
theorem shortening_coupling_general
    (hno23 : ¬ ∃ H23 : Fin (1 * (23 - 1)) → SympVec (Fp 2) 23,
      IsStabilizerCode (Fp 2) (Fp 2) 23 1 9 H23 ∧ IsTypeIIBinary H23) :
    ¬ ∃ H24 : Fin (1 * (24 - 0)) → SympVec (Fp 2) 24,
      IsStabilizerCode (Fp 2) (Fp 2) 24 0 10 H24 ∧ IsTypeIIBinary H24 := by
  apply shortening_coupling_theorem
  rintro ⟨H23, hpure23, htypeII23⟩
  exact hno23 ⟨H23, pure_implies_stabilizerCode hpure23, htypeII23⟩

/-- **Theorem 4C (Shortening Coupling Theorem — Exact-Distance `[[23, 1, = 9]]_2` / `[[24, 0, = 10]]_2` Form):**
    Shortening any exact-distance `[[24, 0, 10]]_2` Type II code on an active coordinate of a
    weight-10 stabilizer produces a pure Type II `[[23, 1, 9]]_2` code of **exact** minimum distance `9`! -/
theorem shortening_coupling_exact
    (hno23 : ¬ ∃ H23 : Fin (1 * (23 - 1)) → SympVec (Fp 2) 23,
      IsExactStabilizerCode (Fp 2) (Fp 2) 23 1 9 H23 ∧
      IsPureStabilizerCode (Fp 2) (Fp 2) 23 1 9 H23 ∧
      IsTypeIIBinary H23) :
    ¬ ∃ H24 : Fin (1 * (24 - 0)) → SympVec (Fp 2) 24,
      IsExactStabilizerCode (Fp 2) (Fp 2) 24 0 10 H24 ∧ IsTypeIIBinary H24 := by
  rintro ⟨H24, ⟨hcode24, ⟨v₀, hv₀_log, hv₀_wt⟩⟩, htypeII24⟩
  have hpure24 : IsPureStabilizerCode (Fp 2) (Fp 2) 24 0 10 H24 :=
    selfDual_stabilizerCode_isPure hcode24
  unfold IsNontrivialLogical at hv₀_log
  simp only [↓reduceIte] at hv₀_log
  rcases hv₀_log with ⟨hv₀_dual, hv₀_ne⟩
  rcases exists_active_coord hv₀_ne with ⟨p, hp_wt⟩
  rcases pure_puncturing_at (K := Fp 2) (F := Fp 2) (by decide : 2 ≤ 10) p H24 hpure24 with
    ⟨_, H23, hpure23, hsub23⟩
  have htypeII23 : IsTypeIIBinary H23 := by
    intro u' hu'
    rcases (hsub23 u').mp hu' with ⟨u, hu_sub, hu_proj0, rfl⟩
    have heven_u : sympWeight u % 2 = 0 := htypeII24 u hu_sub
    have hwt_eq : sympWeight u = sympWeight (punctureAt p u) := by
      conv => lhs; rw [← spliceAt_puncture_proj p u]
      rw [sympWeight_spliceAt, hu_proj0, (sympWeight_eq_zero_iff (0 : SympVec (Fp 2) 1)).mpr rfl, Nat.add_zero]
    rw [← hwt_eq]; exact heven_u
  -- Witness `w'₀ = punctureAt p v₀ ∈ C'_{23}^⊥ \ C'_{23}` of exact weight `10 - 1 = 9`!
  let w'₀ : SympVec (Fp 2) 23 := punctureAt p v₀
  have hw'₀_wt : sympWeight w'₀ = 9 := by
    have hsplit : sympWeight v₀ = sympWeight w'₀ + sympWeight (projAt p v₀) := by
      conv => lhs; rw [← spliceAt_puncture_proj p v₀]
      exact sympWeight_spliceAt p w'₀ (projAt p v₀)
    omega
  have hw'₀_dual : stabDual (Fp 2) H23 w'₀ := by
    intro t
    have ht_sub : stabSubspace (Fp 2) H23 (H23 t) :=
      ⟨fun l => if l = t then 1 else 0, (linCombSymp_single t H23).symm⟩
    rcases (hsub23 (H23 t)).mp ht_sub with ⟨u, hu_sub, hu_proj0, hu_punc⟩
    have huv₀ : traceSympForm (K := Fp 2) u v₀ = 0 :=
      stabDual_ortho_subspace hu_sub hv₀_dual
    rw [← spliceAt_puncture_proj p u, ← spliceAt_puncture_proj p v₀,
        hu_proj0, hu_punc, traceSympForm_spliceAt, traceSympForm_zero_left, QField.add_zero] at huv₀
    exact huv₀
  have hw'₀_notsub : ¬ stabSubspace (Fp 2) H23 w'₀ := by
    intro hsub
    have heven := htypeII23 w'₀ hsub
    rw [hw'₀_wt] at heven
    omega
  apply hno23
  refine ⟨H23, ⟨pure_implies_stabilizerCode hpure23, ⟨w'₀, ?_, hw'₀_wt⟩⟩, hpure23, htypeII23⟩
  unfold IsNontrivialLogical
  simp [hw'₀_dual, hw'₀_notsub]

end QecCert

import QecCert.Reflection.Farkas

/-!
# Reflection Bridge B: exact rational `LDLᵀ` positive semidefiniteness

A dual SDP block is given by cleared integers: `Y = Y_int / (sL² sD)`, `L = L_int / sL`,
`D = D_int / sD`. `checkLDLTBlock` verifies, by pure kernel evaluation over the lower triangle only,
1. `D_int[k] ≥ 0`,
2. `L_int` is lower triangular (`L_int[i, k] = 0` for `k > i`),
3. `Y_int` is symmetric and `Y_int[i, j] = ∑_{k ≤ j} L_int[i, k] D_int[k] L_int[j, k]` for `j ≤ i`.
`ldlt_psd_of_check` turns this into the exact identity `Y = L diag(D) Lᵀ` over `ℚ`, `D ≥ 0`, and
`∀ v, 0 ≤ vᵀ Y v` (via `ldlt_psd` of `QecCert/FarkasAndLDLT.lean`).
-/

namespace QecCert

def checkLDLTBlock (m : Nat) (Yt Lt : Braun (Braun Int)) (Dt : Braun Int) (fuel : Nat) : Bool :=
  allRange (fun k => decide (0 ≤ Dt.getD 0 k)) fuel 0 m &&
  allRange (fun i => allRange (fun k => decide (tabAt Lt i k = 0)) fuel (i + 1) (m - (i + 1))) fuel 0 m &&
  allRange (fun i => allRange (fun j =>
      decide (tabAt Yt i j = tabAt Yt j i) &&
      decide (tabAt Yt i j = sumRangeInt (fun k => tabAt Lt i k * Dt.getD 0 k * tabAt Lt j k) fuel 0 (j + 1)))
    fuel 0 (i + 1)) fuel 0 m

theorem linSumInt_zero_tail (g : Nat → Int) (b : Nat) :
    ∀ e : Nat, (∀ t, b ≤ t → t < b + e → g t = 0) → linSumInt g 0 (b + e) = linSumInt g 0 b
  | 0, _ => rfl
  | e + 1, hz => by
    rw [← Nat.add_assoc, linSumInt, Nat.zero_add, hz (b + e) (by omega) (by omega), Int.add_zero]
    exact linSumInt_zero_tail g b e (fun t h1 h2 => hz t h1 (by omega))

/-- **Cleared-integer `LDLᵀ` soundness.** -/
theorem ldlt_psd_of_check (m : Nat) (Yt Lt : Braun (Braun Int)) (Dt : Braun Int)
    (sL sD : Nat) (hsL : 0 < sL) (hsD : 0 < sD) (fuel : Nat) (hfuel : m ≤ 2 ^ fuel)
    (hcheck : checkLDLTBlock m Yt Lt Dt fuel = true) :
    let Y : Fin m → Fin m → ℚ := fun i j =>
      QRat.mk (tabAt Yt i.val j.val) (sL * sD * sL) (Nat.mul_pos (Nat.mul_pos hsL hsD) hsL)
    let L : Fin m → Fin m → ℚ := fun i k => QRat.mk (tabAt Lt i.val k.val) sL hsL
    let D : Fin m → ℚ := fun k => QRat.mk (Dt.getD 0 k.val) sD hsD
    (∀ i j : Fin m, Y i j = finSum (fun k : Fin m => L i k * D k * L j k)) ∧
    (∀ k : Fin m, (0 : ℚ) ≤ D k) ∧
    (∀ v : Fin m → ℚ, (0 : ℚ) ≤ quadForm Y v) := by
  intro Y L D
  have hsY : 0 < sL * sD * sL := Nat.mul_pos (Nat.mul_pos hsL hsD) hsL
  unfold checkLDLTBlock at hcheck
  simp only [Bool.and_eq_true] at hcheck
  obtain ⟨⟨hd, hl⟩, hy⟩ := hcheck
  have hD : ∀ k : Fin m, (0 : ℚ) ≤ D k := fun k =>
    QRat.mk_nonneg hsD (of_decide_eq_true (forall_lt_of_allRange _ fuel m hd k.val k.isLt))
  have hLup : ∀ i k, i < m → i < k → k < m → tabAt Lt i k = 0 := by
    intro i k him hik hkm
    have hi := forall_lt_of_allRange _ fuel m hl i him
    exact of_decide_eq_true (of_allRange _ fuel (i + 1) (m - (i + 1)) hi k (by omega) (by omega))
  let g : Nat → Nat → Nat → Int := fun i j k => tabAt Lt i k * Dt.getD 0 k * tabAt Lt j k
  have hlow : ∀ i j, i < m → j ≤ i →
      tabAt Yt i j = tabAt Yt j i ∧ tabAt Yt i j = linSumInt (g i j) 0 m := by
    intro i j him hji
    have hi := forall_lt_of_allRange _ fuel m hy i him
    have hj := of_allRange _ fuel 0 (i + 1) hi j (Nat.zero_le _) (by omega)
    simp only [Bool.and_eq_true] at hj
    obtain ⟨hsym, hsum⟩ := hj
    refine ⟨of_decide_eq_true hsym, ?_⟩
    have hs := of_decide_eq_true hsum
    rw [sumRangeInt_eq _ fuel 0 (j + 1) (by omega)] at hs
    rw [hs]
    have hsplit : m = (j + 1) + (m - (j + 1)) := by omega
    conv => rhs; rw [hsplit]
    symm
    apply linSumInt_zero_tail
    intro t ht1 ht2
    show tabAt Lt i t * Dt.getD 0 t * tabAt Lt j t = 0
    rw [hLup j t (by omega) (by omega) (by omega), Int.mul_zero]
  have hY : ∀ i j : Fin m, Y i j = finSum (fun k : Fin m => L i k * D k * L j k) := by
    intro i j
    have hterm : (fun k : Fin m => L i k * D k * L j k) =
        (fun k : Fin m => QRat.mk (g i.val j.val k.val) (sL * sD * sL) hsY) := by
      funext k
      show QRat.mk _ sL hsL * QRat.mk _ sD hsD * QRat.mk _ sL hsL = _
      rw [QRat.mk_mul, QRat.mk_mul]
    rw [hterm, finSum_mk (sL * sD * sL) hsY _ (g i.val j.val) (fun _ => rfl)]
    show QRat.mk (tabAt Yt i.val j.val) _ _ = _
    apply QRat.mk_congr_num
    by_cases hji : j.val ≤ i.val
    · exact (hlow i.val j.val i.isLt hji).2
    · obtain ⟨hsym, hsum⟩ := hlow j.val i.val j.isLt (by omega)
      rw [← hsym, hsum]
      apply linSumInt_congr
      intro t _
      show tabAt Lt j.val (0 + t) * Dt.getD 0 (0 + t) * tabAt Lt i.val (0 + t) =
           tabAt Lt i.val (0 + t) * Dt.getD 0 (0 + t) * tabAt Lt j.val (0 + t)
      rw [Int.mul_comm (tabAt Lt j.val (0 + t)) (Dt.getD 0 (0 + t)),
          Int.mul_comm (tabAt Lt i.val (0 + t)) (Dt.getD 0 (0 + t)),
          Int.mul_assoc, Int.mul_assoc, Int.mul_comm (tabAt Lt j.val (0 + t))]
  exact ⟨hY, hD, ldlt_psd Y L D hY hD⟩

/-! ## Reduced-fraction `RatPair` (`Int × Nat`) `LDLᵀ` checker (avoids `sL² sD` LCM blowup) -/

def ratTabAt (t : Braun (Braun RatPair)) (i j : Nat) : RatPair :=
  (t.getD .empty i).getD (0, 1) j

def checkLDLTBlockRat (m : Nat) (Yt Lt : Braun (Braun RatPair)) (Dt : Braun RatPair) (fuel : Nat) : Bool :=
  allRange (fun k => decide (0 ≤ (Dt.getD (0, 1) k).1)) fuel 0 m &&
  allRange (fun i => allRange (fun k => decide ((ratTabAt Lt i k).1 = 0)) fuel (i + 1) (m - (i + 1))) fuel 0 m &&
  allRange (fun i => allRange (fun j =>
      rEq (ratTabAt Yt i j) (ratTabAt Yt j i) &&
      rEq (ratTabAt Yt i j)
        (sumRangeRat (fun k => rMul (ratTabAt Lt i k) (rMul (Dt.getD (0, 1) k) (ratTabAt Lt j k))) fuel 0 (j + 1)))
    fuel 0 (i + 1)) fuel 0 m

private theorem linSumRatQ_zero_tail (g : Nat → ℚ) (b : Nat) :
    ∀ e : Nat, (∀ t, b ≤ t → t < b + e → g t = 0) →
      linSumField g 0 (b + e) = linSumField g 0 b
  | 0, _ => rfl
  | e + 1, hz => by
    rw [← Nat.add_assoc, linSumField, Nat.zero_add, hz (b + e) (by omega) (by omega), QField.add_zero]
    exact linSumRatQ_zero_tail g b e (fun t h1 h2 => hz t h1 (by omega))

theorem ldlt_rat_psd_of_check (m : Nat) (Yt Lt : Braun (Braun RatPair)) (Dt : Braun RatPair)
    (fuel : Nat) (hfuel : m ≤ 2 ^ fuel)
    (hcheck : checkLDLTBlockRat m Yt Lt Dt fuel = true) :
    let Y : Fin m → Fin m → ℚ := fun i j => ratToQ (ratTabAt Yt i.val j.val)
    let L : Fin m → Fin m → ℚ := fun i k => ratToQ (ratTabAt Lt i.val k.val)
    let D : Fin m → ℚ := fun k => ratToQ (Dt.getD (0, 1) k.val)
    (∀ i j : Fin m, Y i j = finSum (fun k : Fin m => L i k * D k * L j k)) ∧
    (∀ k : Fin m, (0 : ℚ) ≤ D k) ∧
    (∀ v : Fin m → ℚ, (0 : ℚ) ≤ quadForm Y v) := by
  intro Y L D
  unfold checkLDLTBlockRat at hcheck
  simp only [Bool.and_eq_true] at hcheck
  obtain ⟨⟨hd, hl⟩, hy⟩ := hcheck
  have hD : ∀ k : Fin m, (0 : ℚ) ≤ D k := fun k =>
    QRat.mk_nonneg (safePos_pos _) (of_decide_eq_true (forall_lt_of_allRange _ fuel m hd k.val k.isLt))
  have hLup : ∀ i k, i < m → i < k → k < m → ratToQ (ratTabAt Lt i k) = 0 := by
    intro i k him hik hkm
    have hi := forall_lt_of_allRange _ fuel m hl i him
    have hz := of_decide_eq_true (of_allRange _ fuel (i + 1) (m - (i + 1)) hi k (by omega) (by omega))
    unfold ratToQ
    rw [hz, QRat.mk_zero]
  let g : Nat → Nat → Nat → RatPair := fun i j k =>
    rMul (ratTabAt Lt i k) (rMul (Dt.getD (0, 1) k) (ratTabAt Lt j k))
  let gQ : Nat → Nat → Nat → ℚ := fun i j k =>
    ratToQ (ratTabAt Lt i k) * ratToQ (Dt.getD (0, 1) k) * ratToQ (ratTabAt Lt j k)
  have hgQ : ∀ i j k, ratToQ (g i j k) = gQ i j k := fun i j k => by
    show ratToQ (rMul _ (rMul _ _)) = _
    rw [ratToQ_rMul, ratToQ_rMul, ← QField.mul_assoc]
  have hlow : ∀ i j, i < m → j ≤ i →
      ratToQ (ratTabAt Yt i j) = ratToQ (ratTabAt Yt j i) ∧
      ratToQ (ratTabAt Yt i j) = linSumField (gQ i j) 0 m := by
    intro i j him hji
    have hi := forall_lt_of_allRange _ fuel m hy i him
    have hj := of_allRange _ fuel 0 (i + 1) hi j (Nat.zero_le _) (by omega)
    simp only [Bool.and_eq_true] at hj
    obtain ⟨hsym, hsum⟩ := hj
    refine ⟨ratToQ_of_rEq hsym, ?_⟩
    have hsumQ := ratToQ_of_rEq hsum
    rw [ratToQ_sumRangeRat _ fuel 0 (j + 1) (by omega), sumRangeField_eq _ fuel 0 (j + 1) (by omega)] at hsumQ
    rw [hsumQ]
    have hcongr : linSumField (fun t => ratToQ (g i j t)) 0 (j + 1) = linSumField (gQ i j) 0 (j + 1) := by
      clear hsumQ hsym hsum hi hl hd
      induction (j + 1) with
      | zero => rfl
      | succ len ih => simp only [linSumField]; rw [ih, hgQ]
    rw [hcongr]
    have hsplit : m = (j + 1) + (m - (j + 1)) := by omega
    conv => rhs; rw [hsplit]
    symm
    apply linSumRatQ_zero_tail
    intro t ht1 ht2
    show ratToQ (ratTabAt Lt i t) * ratToQ (Dt.getD (0, 1) t) * ratToQ (ratTabAt Lt j t) = 0
    rw [hLup j t (by omega) (by omega) (by omega), QField.mul_zero]
  have hY : ∀ i j : Fin m, Y i j = finSum (fun k : Fin m => L i k * D k * L j k) := by
    intro i j
    rw [finSum_eq_linSumField _ (gQ i.val j.val) (fun _ => rfl)]
    by_cases hji : j.val ≤ i.val
    · exact (hlow i.val j.val i.isLt hji).2
    · obtain ⟨hsym, hsum⟩ := hlow j.val i.val j.isLt (by omega)
      show ratToQ (ratTabAt Yt i.val j.val) = _
      rw [← hsym, hsum]
      suffices ∀ (a b len : Nat), linSumField (gQ b a) 0 len = linSumField (gQ a b) 0 len from
        this i.val j.val m
      intro a b len
      induction len with
      | zero => rfl
      | succ k ih =>
        simp only [linSumField, Nat.zero_add]
        rw [ih]
        apply congrArg₂ HAdd.hAdd rfl
        show gQ b a k = gQ a b k
        dsimp only [gQ]
        rw [QField.mul_assoc (ratToQ (ratTabAt Lt b k)),
            QField.mul_comm (ratToQ (Dt.getD (0, 1) k)) (ratToQ (ratTabAt Lt a k)),
            ← QField.mul_assoc,
            QField.mul_comm (ratToQ (ratTabAt Lt b k)) (ratToQ (ratTabAt Lt a k)),
            QField.mul_assoc,
            QField.mul_comm (ratToQ (ratTabAt Lt b k)) (ratToQ (Dt.getD (0, 1) k)),
            ← QField.mul_assoc]
  exact ⟨hY, hD, ldlt_psd Y L D hY hD⟩

end QecCert

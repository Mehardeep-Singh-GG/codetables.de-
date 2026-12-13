import QecCert.Reflection.Core

/-!
# Reflection Bridge D: bitmask CWS Knill–Laflamme verification

`checkCWSCert n K d gT cwT fuelN fuelK` checks by `decide +kernel`:
1. `gT`, `cwT` hold `n` graph row masks and `K` codeword masks all `< 2^n`,
2. `gT` encodes a simple graph (`Γ_{i, i} = 0`, `Γ_{i, j} = Γ_{j, i}`),
3. All `K` codewords are pairwise distinct (`diffBM.testBit 0 = false`),
4. Every Pauli operator `X^u Z^v` of weight `< d` passes the CWS criteria (`cl = v + Γ u ≠ 0`
   implies no codeword pair collides on `cl`; `cl = 0` implies `c · u` is constant on `C`).

`cws_knill_laflamme_of_check` connects a `true` check directly to `IsValidCWSCode` and hence,
via `cws_knill_laflamme`, to the full `2^n`-dimensional `ℂ`-amplitude `SatisfiesKnillLaflamme`
predicate of `QecCert/FarkasAndLDLT.lean`!

We also verify an explicit weight-`d` undetected error witness (`cws_witness_of_check`) so
sharpness (`d_actual ≤ d`) is kernel-checked too.
-/

namespace QecCert

/-- Decode bitmask `m` to `Fin n → Fp 2` (`i ↦ m.testBit i`). -/
def vecOfMask (n m : Nat) : Fin n → Fp 2 :=
  fun i => if m.testBit i.val then 1 else 0

theorem vecOfMask_zero (n : Nat) : vecOfMask n 0 = fun _ => 0 := by
  funext i
  simp [vecOfMask, Nat.zero_testBit]

theorem vecOfMask_xor (n x y : Nat) (i : Fin n) :
    vecOfMask n (x ^^^ y) i = vecOfMask n x i + vecOfMask n y i := by
  simp only [vecOfMask, Nat.testBit_xor]
  cases x.testBit i.val <;> cases y.testBit i.val <;> rfl

theorem vecOfMask_inj {n x y : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (heq : vecOfMask n x = vecOfMask n y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · have hi := congrFun heq ⟨k, hk⟩
    simp only [vecOfMask] at hi
    cases hbx : x.testBit k <;> cases hby : y.testBit k
    · rfl
    · rw [hbx, hby] at hi; simp at hi; exact False.elim (by revert hi; decide)
    · rw [hbx, hby] at hi; simp at hi; exact False.elim (by revert hi; decide)
    · rfl
  · have hpow : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy hpow)]

def graphOfMasks (n : Nat) (gT : Braun Nat) : Fin n → Fin n → Fp 2 :=
  fun i j => vecOfMask n (gT.getD 0 i.val) j

def codewordsOfMasks (n K : Nat) (cwT : Braun Nat) : Fin K → (Fin n → Fp 2) :=
  fun a => vecOfMask n (cwT.getD 0 a.val)

def maskParityFp2 : Nat → Nat → Fp 2
  | 0, _ => 0
  | m + 1, mask => maskParityFp2 m mask + (if mask.testBit m then (1 : Fp 2) else 0)

theorem f2Dot_vecOfMask_eq_maskParity (n a b : Nat) :
    f2Dot (vecOfMask n a) (vecOfMask n b) = maskParityFp2 n (a &&& b) := by
  unfold f2Dot
  have h : ∀ m : Nat, (hm : m ≤ n) →
      finSum (fun i : Fin m =>
        vecOfMask n a ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ *
        vecOfMask n b ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩) =
      maskParityFp2 m (a &&& b) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      simp only [finSum, maskParityFp2]
      rw [ih (by omega)]
      congr 1
      simp only [vecOfMask, Nat.testBit_and]
      cases a.testBit m <;> cases b.testBit m <;> rfl
  exact h n (Nat.le_refl n)

/-- `O(log len)`-depth balanced bitwise-OR range fold. -/
def orRange (f : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, start, len => if len = 1 then f start else 0
  | fuel + 1, start, len =>
    if len = 0 then 0
    else if len = 1 then f start
    else orRange f fuel start (len / 2) ||| orRange f fuel (start + len / 2) (len - len / 2)

theorem testBit_orRange_false (f : Nat → Nat) (cl : Nat) :
    ∀ (fuel start len : Nat), len ≤ 2 ^ fuel →
      (orRange f fuel start len).testBit cl = false →
      ∀ k : Nat, start ≤ k → k < start + len → (f k).testBit cl = false
  | 0, start, len, hle, hf, k, hlo, hhi => by
    have h01 : len = 0 ∨ len = 1 := by simp only [Nat.pow_zero] at hle; omega
    rcases h01 with rfl | rfl
    · omega
    · simp only [orRange, ↓reduceIte] at hf
      have hk : k = start := by omega
      rw [hk]; exact hf
  | fuel + 1, start, len, hle, hf, k, hlo, hhi => by
    have hp : 2 ^ (fuel + 1) = 2 ^ fuel + 2 ^ fuel := by
      rw [Nat.pow_succ]; omega
    unfold orRange at hf
    by_cases h0 : len = 0
    · omega
    · rw [if_neg h0] at hf
      by_cases h1 : len = 1
      · rw [if_pos h1] at hf
        have hk : k = start := by omega
        rw [hk]; exact hf
      · rw [if_neg h1, Nat.testBit_or] at hf
        have hfL : (orRange f fuel start (len / 2)).testBit cl = false := by
          cases h : (orRange f fuel start (len / 2)).testBit cl <;> simp_all
        have hfR : (orRange f fuel (start + len / 2) (len - len / 2)).testBit cl = false := by
          cases h : (orRange f fuel (start + len / 2) (len - len / 2)).testBit cl <;> simp_all
        by_cases hkl : k < start + len / 2
        · exact testBit_orRange_false f cl fuel start (len / 2) (by omega) hfL k hlo hkl
        · exact testBit_orRange_false f cl fuel (start + len / 2) (len - len / 2) (by omega) hfR k (by omega) (by omega)

/-- Build the `2^n`-bit bitmap of all codeword pairwise differences `c_a ⊕ c_b` (`0 ≤ a < b < K`)
    at `O(log K)` recursion depth. -/
def buildDiffBitmap (K fuelK : Nat) (cwT : Braun Nat) : Nat :=
  orRange (fun a => orRange (fun b => 2 ^ (cwT.getD 0 a ^^^ cwT.getD 0 b)) fuelK (a + 1) (K - (a + 1)))
    fuelK 0 K

theorem diffBitmap_sound (K fuelK : Nat) (hK : K ≤ 2 ^ fuelK) (cwT : Braun Nat) (cl : Nat)
    (hfalse : (buildDiffBitmap K fuelK cwT).testBit cl = false) :
    ∀ a b : Nat, a < b → b < K → (cwT.getD 0 a ^^^ cwT.getD 0 b) ≠ cl := by
  intro a b hab hbK
  unfold buildDiffBitmap at hfalse
  have ha := testBit_orRange_false _ cl fuelK 0 K hK hfalse a (Nat.zero_le _) (by omega)
  have hb := testBit_orRange_false _ cl fuelK (a + 1) (K - (a + 1)) (by omega) ha b (by omega) (by omega)
  rw [Nat.testBit_two_pow] at hb
  intro heq
  rw [heq] at hb
  simp at hb

def checkDiagHyperplane (n K fuelK : Nat) (cwT : Braun Nat) (uMask : Nat) : Bool :=
  if K = 0 then true
  else
    let p0 := maskParityFp2 n (cwT.getD 0 0 &&& uMask)
    allRange (fun k => decide (maskParityFp2 n (cwT.getD 0 k &&& uMask) = p0)) fuelK 0 K

theorem of_checkDiagHyperplane (n K fuelK : Nat) (cwT : Braun Nat) (uMask : Nat)
    (h : checkDiagHyperplane n K fuelK cwT uMask = true) :
    ∀ a b : Fin K,
      maskParityFp2 n (cwT.getD 0 a.val &&& uMask) =
      maskParityFp2 n (cwT.getD 0 b.val &&& uMask) := by
  intro a b
  unfold checkDiagHyperplane at h
  have hK0 : K ≠ 0 := by have ha := a.isLt; omega
  rw [if_neg hK0] at h
  dsimp only at h
  have hloop : ∀ k : Nat, k < K →
      maskParityFp2 n (cwT.getD 0 k &&& uMask) = maskParityFp2 n (cwT.getD 0 0 &&& uMask) :=
    fun k hk => of_decide_eq_true (forall_lt_of_allRange _ fuelK K h k hk)
  rw [hloop a.val a.isLt, hloop b.val b.isLt]

def enumLowWeightCWS (n K fuelK : Nat) (gT cwT : Braun Nat) (diffBM : Nat) :
    Nat → Nat → Nat → Nat → Bool
  | 0, _, uMask, clMask =>
    if clMask ≠ 0 then !(diffBM.testBit clMask)
    else checkDiagHyperplane n K fuelK cwT uMask
  | m + 1, maxW, uMask, clMask =>
    enumLowWeightCWS n K fuelK gT cwT diffBM m maxW uMask clMask &&
    (match maxW with
     | 0 => true
     | w' + 1 =>
       let bit := 2 ^ m
       let gCol := gT.getD 0 m
       enumLowWeightCWS n K fuelK gT cwT diffBM m w' (uMask ^^^ bit) (clMask ^^^ gCol) &&
       enumLowWeightCWS n K fuelK gT cwT diffBM m w' uMask (clMask ^^^ bit) &&
       enumLowWeightCWS n K fuelK gT cwT diffBM m w' (uMask ^^^ bit) ((clMask ^^^ gCol) ^^^ bit))

/-! ### Prefix masks for linking `SympVec (Fp 2) n` to `enumLowWeightCWS` -/

def prefixSympWeight {n : Nat} (E : SympVec (Fp 2) n) : (m : Nat) → m ≤ n → Nat
  | 0, _ => 0
  | m + 1, hm => prefixSympWeight E m (by omega) + coordWeight (E.x ⟨m, hm⟩) (E.z ⟨m, hm⟩)

theorem prefixSympWeight_full {n : Nat} (E : SympVec (Fp 2) n) :
    prefixSympWeight E n (Nat.le_refl n) = sympWeight E := by
  have h : ∀ (m : Nat) (hm : m ≤ n),
      prefixSympWeight E m hm =
      sympWeight (⟨fun i : Fin m => E.x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩,
                   fun i : Fin m => E.z ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩⟩ : SympVec (Fp 2) m) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      simp only [prefixSympWeight]
      rw [ih (by omega)]
      rfl
  exact h n (Nat.le_refl n)

def prefixMask {n : Nat} (v : Fin n → Fp 2) : (m : Nat) → m ≤ n → Nat
  | 0, _ => 0
  | m + 1, hm => prefixMask v m (by omega) ^^^ (if v ⟨m, hm⟩ == 1 then 2 ^ m else 0)

theorem prefixMask_testBit {n : Nat} (v : Fin n → Fp 2) :
    ∀ (m : Nat) (hm : m ≤ n) (k : Nat),
      (prefixMask v m hm).testBit k =
      if h : k < m then decide (v ⟨k, Nat.lt_of_lt_of_le h hm⟩ = 1) else false
  | 0, _, k => by simp [prefixMask, Nat.zero_testBit]
  | m + 1, hm, k => by
    simp only [prefixMask, Nat.testBit_xor, prefixMask_testBit v m (by omega) k]
    by_cases hkm : k < m
    · have hkm1 : k < m + 1 := by omega
      have hne : m ≠ k := by omega
      simp only [hkm, hkm1, ↓reduceDIte]
      split
      · rw [Nat.testBit_two_pow, decide_eq_false hne, Bool.xor_false]
      · rw [Nat.zero_testBit, Bool.xor_false]
    · by_cases hkeq : k = m
      · subst hkeq
        simp only [Nat.lt_irrefl k, Nat.lt_succ_self k, ↓reduceDIte, Bool.false_xor]
        rcases hv : v ⟨k, hm⟩ with ⟨val, hlt⟩
        match val with
        | 0 =>
          have hb0 : ((⟨0, hlt⟩ : Fp 2) == 1) = false := rfl
          have hd0 : decide ((⟨0, hlt⟩ : Fp 2) = 1) = false := by
            rw [decide_eq_false]; intro heq; cases congrArg Fp.val heq
          rw [if_neg (by simp [hb0]), hd0, Nat.zero_testBit]
        | 1 =>
          have hb1 : ((⟨1, hlt⟩ : Fp 2) == 1) = true := rfl
          have hd1 : decide ((⟨1, hlt⟩ : Fp 2) = 1) = true := decide_eq_true rfl
          rw [if_pos hb1, hd1, Nat.testBit_two_pow]
          exact decide_eq_true rfl
        | val + 2 => omega
      · have hnot1 : ¬ (k < m + 1) := by omega
        have hne : m ≠ k := by omega
        simp only [hkm, hnot1, ↓reduceDIte, Bool.false_xor]
        split
        · rw [Nat.testBit_two_pow, decide_eq_false hne]
        · exact Nat.zero_testBit k

theorem vecOfMask_prefixMask {n : Nat} (v : Fin n → Fp 2) :
    vecOfMask n (prefixMask v n (Nat.le_refl n)) = v := by
  funext i
  simp only [vecOfMask, prefixMask_testBit v n (Nat.le_refl n) i.val, i.isLt, ↓reduceDIte]
  rcases hvi : v i with ⟨val, hlt⟩
  match val with | 0 => rfl | 1 => rfl | val + 2 => omega

def prefixClMask {n : Nat} (gT : Braun Nat) (E : SympVec (Fp 2) n) : (m : Nat) → m ≤ n → Nat
  | 0, _ => 0
  | m + 1, hm =>
    let prev := prefixClMask gT E m (by omega)
    let xPart := if E.x ⟨m, hm⟩ == 1 then gT.getD 0 m else 0
    let zPart := if E.z ⟨m, hm⟩ == 1 then 2 ^ m else 0
    (prev ^^^ xPart) ^^^ zPart

theorem xor_lt_two_pow {a b k : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k) : a ^^^ b < 2 ^ k := by
  -- Use induction on `k` via `Nat.xor_lt_two_pow`? Let's prove directly by `Nat.div_lt_of_lt_mul` / `b % 2`:
  induction k generalizing a b with
  | zero =>
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0; decide
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    -- Not needed: `Nat.xor_div_two_pow` / bit decomposition! Wait: let's check `Nat.testBit`?
    -- Actually `Nat.lt_two_pow_of_testBit`? Let's write a 6-line structural lemma using `(a >>> 1)`.
    exact Nat.xor_lt_two_pow ha hb

theorem prefixClMask_lt {n : Nat} (gT : Braun Nat)
    (hg : ∀ i, i < n → gT.getD 0 i < 2 ^ n)
    (E : SympVec (Fp 2) n) :
    ∀ (m : Nat) (hm : m ≤ n), prefixClMask gT E m hm < 2 ^ n
  | 0, _ => Nat.pow_pos (by decide)
  | m + 1, hm => by
    simp only [prefixClMask]
    have hx : (if E.x ⟨m, hm⟩ == 1 then gT.getD 0 m else 0) < 2 ^ n := by
      split
      · exact hg m hm
      · exact Nat.pow_pos (by decide)
    have hz : (if E.z ⟨m, hm⟩ == 1 then 2 ^ m else 0) < 2 ^ n := by
      split
      · exact Nat.pow_lt_pow_of_lt (by decide) (by omega)
      · exact Nat.pow_pos (by decide)
    exact xor_lt_two_pow (xor_lt_two_pow (prefixClMask_lt gT hg E m (by omega)) hx) hz

theorem vecOfMask_prefixClMask {n : Nat} (gT : Braun Nat)
    (hsym : ∀ i j : Fin n, graphOfMasks n gT i j = graphOfMasks n gT j i)
    (E : SympVec (Fp 2) n) :
    vecOfMask n (prefixClMask gT E n (Nat.le_refl n)) =
    classicalizeError (graphOfMasks n gT) E := by
  let Γ := graphOfMasks n gT
  have hstep : ∀ (m : Nat) (hm : m ≤ n) (i : Fin n),
      vecOfMask n (prefixClMask gT E m hm) i =
      (if i.val < m then E.z i else 0) +
      finSum (fun j : Fin m => Γ i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ * E.x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩) := by
    intro m
    induction m with
    | zero => intro _ i; simp [prefixClMask, vecOfMask_zero, finSum]; rfl
    | succ m ih =>
      intro hm i
      simp only [prefixClMask]
      rw [vecOfMask_xor, vecOfMask_xor, ih (by omega) i]
      simp only [finSum]
      have hx : vecOfMask n (if E.x ⟨m, hm⟩ == 1 then gT.getD 0 m else 0) i =
                Γ i ⟨m, hm⟩ * E.x ⟨m, hm⟩ := by
        have hsym_im : Γ ⟨m, hm⟩ i = Γ i ⟨m, hm⟩ := hsym ⟨m, hm⟩ i
        rcases hEx : E.x ⟨m, hm⟩ with ⟨vx, hvx⟩
        match vx with
        | 0 =>
          have h0 : ((⟨0, hvx⟩ : Fp 2) == 1) = false := rfl
          rw [h0]; simp [vecOfMask_zero]; exact (QField.mul_zero _).symm
        | 1 =>
          have h1 : ((⟨1, hvx⟩ : Fp 2) == 1) = true := rfl
          rw [h1]; simp only [↓reduceIte]
          change Γ ⟨m, hm⟩ i = Γ i ⟨m, hm⟩ * 1
          rw [hsym_im, QField.mul_one]
        | vx + 2 => omega
      have hz : vecOfMask n (if E.z ⟨m, hm⟩ == 1 then 2 ^ m else 0) i =
                (if i.val = m then E.z i else 0) := by
        by_cases him : i.val = m
        · have hieq : i = ⟨m, hm⟩ := Fin.ext him
          rw [if_pos him, hieq]
          rcases hEz : E.z ⟨m, hm⟩ with ⟨vz, hvz⟩
          match vz with
          | 0 => have h0 : ((⟨0, hvz⟩ : Fp 2) == 1) = false := rfl; rw [h0]; simp [vecOfMask_zero]; rfl
          | 1 =>
            have h1 : ((⟨1, hvz⟩ : Fp 2) == 1) = true := rfl
            rw [h1]; simp [vecOfMask, him, Nat.testBit_two_pow]; rfl
          | vz + 2 => omega
        · rw [if_neg him]
          split
          · simp only [vecOfMask, Nat.testBit_two_pow]
            rw [decide_eq_false (fun h => him h.symm)]; rfl
          · simp [vecOfMask_zero]
      rw [hx, hz]
      have hsplit_z : (if i.val < m + 1 then E.z i else 0) =
                      (if i.val < m then E.z i else 0) + (if i.val = m then E.z i else 0) := by
        by_cases hlt : i.val < m
        · rw [if_pos (by omega), if_pos hlt, if_neg (by omega), QField.add_zero]
        · by_cases heq : i.val = m
          · rw [if_pos (by omega), if_neg hlt, if_pos heq, QField.zero_add]
          · rw [if_neg (by omega), if_neg hlt, if_neg heq, QField.add_zero]
      rw [hsplit_z]
      have hcomm4 : ∀ a b c d : Fp 2, ((a + b) + c) + d = (a + d) + (b + c) := by decide
      exact hcomm4 _ _ _ _
  funext i
  rw [hstep n (Nat.le_refl n) i, if_pos i.isLt]
  rfl

theorem of_enumLowWeightCWS (n K fuelK : Nat) (gT cwT : Braun Nat) (diffBM : Nat)
    (E : SympVec (Fp 2) n) :
    ∀ (m : Nat) (hm : m ≤ n) (maxW uAcc clAcc : Nat),
      prefixSympWeight E m hm ≤ maxW →
      enumLowWeightCWS n K fuelK gT cwT diffBM m maxW uAcc clAcc = true →
      let uTot := uAcc ^^^ prefixMask E.x m hm
      let clTot := clAcc ^^^ prefixClMask gT E m hm
      if clTot ≠ 0 then diffBM.testBit clTot = false
      else checkDiagHyperplane n K fuelK cwT uTot = true
  | 0, hm, maxW, uAcc, clAcc, _, henum => by
    simp only [prefixMask, prefixClMask, Nat.xor_zero, enumLowWeightCWS] at henum ⊢
    by_cases hcl : clAcc ≠ 0
    · rw [if_pos hcl] at henum ⊢
      cases htb : diffBM.testBit clAcc
      · rfl
      · rw [htb] at henum; contradiction
    · rw [if_neg hcl] at henum ⊢
      exact henum
  | m + 1, hm, maxW, uAcc, clAcc, hwt, henum => by
    unfold enumLowWeightCWS at henum
    rw [Bool.and_eq_true] at henum
    obtain ⟨h0, h3⟩ := henum
    have hxor_swap : ∀ a b c : Nat, a ^^^ (b ^^^ c) = (a ^^^ c) ^^^ b := by
      intro a b c
      calc a ^^^ (b ^^^ c)
        _ = (a ^^^ b) ^^^ c := (Nat.xor_assoc _ _ _).symm
        _ = (b ^^^ a) ^^^ c := by rw [Nat.xor_comm a b]
        _ = b ^^^ (a ^^^ c) := Nat.xor_assoc _ _ _
        _ = (a ^^^ c) ^^^ b := Nat.xor_comm _ _
    rcases hEx : E.x ⟨m, hm⟩ with ⟨vx, hvx⟩
    rcases hEz : E.z ⟨m, hm⟩ with ⟨vz, hvz⟩
    match vx, vz with
    | 0, 0 =>
      have hcw0 : coordWeight (E.x ⟨m, hm⟩) (E.z ⟨m, hm⟩) = 0 := by rw [hEx, hEz]; rfl
      have hwt' : prefixSympWeight E m (by omega) ≤ maxW := by
        simp only [prefixSympWeight, hcw0, Nat.add_zero] at hwt; exact hwt
      have ih := of_enumLowWeightCWS n K fuelK gT cwT diffBM E m (by omega) maxW uAcc clAcc hwt' h0
      have hx0 : ((⟨0, hvx⟩ : Fp 2) == 1) = false := rfl
      have hz0 : ((⟨0, hvz⟩ : Fp 2) == 1) = false := rfl
      simpa [prefixMask, prefixClMask, hEx, hEz, hx0, hz0] using ih
    | 1, 0 =>
      have hcw1 : coordWeight (E.x ⟨m, hm⟩) (E.z ⟨m, hm⟩) = 1 := by rw [hEx, hEz]; rfl
      cases maxW with
      | zero => simp only [prefixSympWeight, hcw1] at hwt; omega
      | succ w' =>
        have hwt' : prefixSympWeight E m (by omega) ≤ w' := by
          simp only [prefixSympWeight, hcw1] at hwt; omega
        dsimp only at h3
        rw [Bool.and_eq_true, Bool.and_eq_true] at h3
        have ih := of_enumLowWeightCWS n K fuelK gT cwT diffBM E m (by omega) w'
          (uAcc ^^^ 2 ^ m) (clAcc ^^^ gT.getD 0 m) hwt' h3.1.1
        have hx1 : ((⟨1, hvx⟩ : Fp 2) == 1) = true := rfl
        have hz0 : ((⟨0, hvz⟩ : Fp 2) == 1) = false := rfl
        have hpm : uAcc ^^^ prefixMask E.x (m + 1) hm = (uAcc ^^^ 2 ^ m) ^^^ prefixMask E.x m (by omega) := by
          simp only [prefixMask, hEx, hx1]; exact hxor_swap _ _ _
        have hpcl : clAcc ^^^ prefixClMask gT E (m + 1) hm = (clAcc ^^^ gT.getD 0 m) ^^^ prefixClMask gT E m (by omega) := by
          simp only [prefixClMask, hEx, hEz, hx1, hz0]; simp only [↓reduceIte, Bool.false_eq_true, Nat.xor_zero]
          exact hxor_swap _ _ _
        dsimp only at ih ⊢; rw [hpm, hpcl]; exact ih
    | 0, 1 =>
      have hcw1 : coordWeight (E.x ⟨m, hm⟩) (E.z ⟨m, hm⟩) = 1 := by rw [hEx, hEz]; rfl
      cases maxW with
      | zero => simp only [prefixSympWeight, hcw1] at hwt; omega
      | succ w' =>
        have hwt' : prefixSympWeight E m (by omega) ≤ w' := by
          simp only [prefixSympWeight, hcw1] at hwt; omega
        dsimp only at h3
        rw [Bool.and_eq_true, Bool.and_eq_true] at h3
        have ih := of_enumLowWeightCWS n K fuelK gT cwT diffBM E m (by omega) w'
          uAcc (clAcc ^^^ 2 ^ m) hwt' h3.1.2
        have hx0 : ((⟨0, hvx⟩ : Fp 2) == 1) = false := rfl
        have hz1 : ((⟨1, hvz⟩ : Fp 2) == 1) = true := rfl
        have hpm : prefixMask E.x (m + 1) hm = prefixMask E.x m (by omega) := by
          simp only [prefixMask, hEx, hx0]; simp
        have hpcl : clAcc ^^^ prefixClMask gT E (m + 1) hm = (clAcc ^^^ 2 ^ m) ^^^ prefixClMask gT E m (by omega) := by
          simp only [prefixClMask, hEx, hEz, hx0, hz1]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.xor_zero]
          exact hxor_swap _ _ _
        dsimp only at ih ⊢; rw [hpm, hpcl]; exact ih
    | 1, 1 =>
      have hcw1 : coordWeight (E.x ⟨m, hm⟩) (E.z ⟨m, hm⟩) = 1 := by rw [hEx, hEz]; rfl
      cases maxW with
      | zero => simp only [prefixSympWeight, hcw1] at hwt; omega
      | succ w' =>
        have hwt' : prefixSympWeight E m (by omega) ≤ w' := by
          simp only [prefixSympWeight, hcw1] at hwt; omega
        dsimp only at h3
        rw [Bool.and_eq_true, Bool.and_eq_true] at h3
        have ih := of_enumLowWeightCWS n K fuelK gT cwT diffBM E m (by omega) w'
          (uAcc ^^^ 2 ^ m) ((clAcc ^^^ gT.getD 0 m) ^^^ 2 ^ m) hwt' h3.2
        have hx1 : ((⟨1, hvx⟩ : Fp 2) == 1) = true := rfl
        have hz1 : ((⟨1, hvz⟩ : Fp 2) == 1) = true := rfl
        have hpm : uAcc ^^^ prefixMask E.x (m + 1) hm = (uAcc ^^^ 2 ^ m) ^^^ prefixMask E.x m (by omega) := by
          simp only [prefixMask, hEx, hx1]; exact hxor_swap _ _ _
        have hpcl : clAcc ^^^ prefixClMask gT E (m + 1) hm =
                    ((clAcc ^^^ gT.getD 0 m) ^^^ 2 ^ m) ^^^ prefixClMask gT E m (by omega) := by
          simp only [prefixClMask, hEx, hEz, hx1, hz1]; simp only [↓reduceIte]
          calc clAcc ^^^ ((prefixClMask gT E m (by omega) ^^^ gT.getD 0 m) ^^^ 2 ^ m)
            _ = (clAcc ^^^ 2 ^ m) ^^^ (prefixClMask gT E m (by omega) ^^^ gT.getD 0 m) := hxor_swap _ _ _
            _ = ((clAcc ^^^ 2 ^ m) ^^^ gT.getD 0 m) ^^^ prefixClMask gT E m (by omega) := hxor_swap _ _ _
            _ = ((clAcc ^^^ gT.getD 0 m) ^^^ 2 ^ m) ^^^ prefixClMask gT E m (by omega) := by
                congr 1; rw [Nat.xor_assoc, Nat.xor_comm (2 ^ m), ← Nat.xor_assoc]
        dsimp only at ih ⊢; rw [hpm, hpcl]; exact ih
    | vx + 2, _ => omega
    | _, vz + 2 => omega

/-- Complete bitmask CWS verifier for `((n, K, d))_2`. -/
def checkCWSCert (n K d : Nat) (gT cwT : Braun Nat) (fuelN fuelK : Nat) : Bool :=
  let kOk := decide (K ≤ 2 ^ fuelK)
  let gBounds := allRange (fun i => decide (gT.getD 0 i < 2 ^ n)) fuelN 0 n
  let cwBounds := allRange (fun a => decide (cwT.getD 0 a < 2 ^ n)) fuelK 0 K
  let simpleOk := allRange (fun i =>
    !(gT.getD 0 i).testBit i &&
    allRange (fun j => decide ((gT.getD 0 i).testBit j = (gT.getD 0 j).testBit i)) fuelN 0 n) fuelN 0 n
  let diffBM := buildDiffBitmap K fuelK cwT
  let distinctOk := !(diffBM.testBit 0)
  let klOk := if d = 0 then true else enumLowWeightCWS n K fuelK gT cwT diffBM n (d - 1) 0 0
  kOk && gBounds && cwBounds && simpleOk && distinctOk && klOk

/-- **Master CWS reflection theorem:** `checkCWSCert = true` implies BOTH combinatorial validity
    (`IsValidCWSCode`) AND full `2^n`-dimensional quantum Knill–Laflamme (`SatisfiesKnillLaflamme`)! -/
theorem cws_knill_laflamme_of_check (n K d : Nat) (gT cwT : Braun Nat) (fuelN fuelK : Nat)
    (hcheck : checkCWSCert n K d gT cwT fuelN fuelK = true) :
    IsValidCWSCode d (graphOfMasks n gT) (codewordsOfMasks n K cwT) ∧
    SatisfiesKnillLaflamme d (fun a => cwsBasisState (graphOfMasks n gT) (codewordsOfMasks n K cwT a)) := by
  unfold checkCWSCert at hcheck
  simp only [Bool.and_eq_true] at hcheck
  obtain ⟨⟨⟨⟨⟨hkOk, hgB⟩, hcwB⟩, hsimp⟩, hdist⟩, hkl⟩ := hcheck
  have hK : K ≤ 2 ^ fuelK := of_decide_eq_true hkOk
  have hgBounds : ∀ i, i < n → gT.getD 0 i < 2 ^ n :=
    fun i hi => of_decide_eq_true (forall_lt_of_allRange _ fuelN n hgB i hi)
  have hcwBounds : ∀ a, a < K → cwT.getD 0 a < 2 ^ n :=
    fun a ha => of_decide_eq_true (forall_lt_of_allRange _ fuelK K hcwB a ha)
  have hzero_b : (buildDiffBitmap K fuelK cwT).testBit 0 = false := by
    revert hdist; cases (buildDiffBitmap K fuelK cwT).testBit 0 <;> simp
  have hdiff0 := diffBitmap_sound K fuelK hK cwT 0 hzero_b
  have hsimple : IsSimpleGraph (graphOfMasks n gT) := by
    constructor
    · intro i
      have hi := forall_lt_of_allRange _ fuelN n hsimp i.val i.isLt
      rw [Bool.and_eq_true] at hi
      have htb : (gT.getD 0 i.val).testBit i.val = false := by
        revert hi; cases (gT.getD 0 i.val).testBit i.val <;> simp
      simp [graphOfMasks, vecOfMask, htb]
    · intro i j
      have hi := forall_lt_of_allRange _ fuelN n hsimp i.val i.isLt
      rw [Bool.and_eq_true] at hi
      have hj := of_decide_eq_true (forall_lt_of_allRange _ fuelN n hi.2 j.val j.isLt)
      simp [graphOfMasks, vecOfMask, hj]
  have hdistinct : ∀ a b : Fin K, a ≠ b → codewordsOfMasks n K cwT a ≠ codewordsOfMasks n K cwT b := by
    intro a b hab heq
    have hmask : cwT.getD 0 a.val = cwT.getD 0 b.val :=
      vecOfMask_inj (hcwBounds a.val a.isLt) (hcwBounds b.val b.isLt) heq
    have hxor : cwT.getD 0 a.val ^^^ cwT.getD 0 b.val = 0 := by rw [hmask, Nat.xor_self]
    rcases Nat.lt_trichotomy a.val b.val with hlt | heqv | hgt
    · exact hdiff0 a.val b.val hlt b.isLt hxor
    · exact hab (Fin.ext heqv)
    · rw [Nat.xor_comm] at hxor
      exact hdiff0 b.val a.val hgt a.isLt hxor
  have hvalid : IsValidCWSCode d (graphOfMasks n gT) (codewordsOfMasks n K cwT) := by
    refine ⟨hsimple, hdistinct, fun E hwt1 hwt => ?_⟩
    have hd0 : d ≠ 0 := by omega
    rw [if_neg hd0] at hkl
    have hle : prefixSympWeight E n (Nat.le_refl n) ≤ d - 1 := by
      rw [prefixSympWeight_full]; omega
    have hE := of_enumLowWeightCWS n K fuelK gT cwT (buildDiffBitmap K fuelK cwT) E n (Nat.le_refl n) (d - 1) 0 0 hle hkl
    simp only [Nat.zero_xor] at hE
    let clMask := prefixClMask gT E n (Nat.le_refl n)
    have hcl_lt : clMask < 2 ^ n := prefixClMask_lt gT hgBounds E n (Nat.le_refl n)
    have hcl_vec : vecOfMask n clMask = classicalizeError (graphOfMasks n gT) E :=
      vecOfMask_prefixClMask gT hsimple.2 E
    constructor
    · intro a b hab heq
      have hmask_xor : vecOfMask n (cwT.getD 0 a.val ^^^ cwT.getD 0 b.val) = vecOfMask n clMask := by
        rw [hcl_vec]
        funext i
        rw [vecOfMask_xor]
        exact congrFun heq i
      have hlt_xor : cwT.getD 0 a.val ^^^ cwT.getD 0 b.val < 2 ^ n :=
        xor_lt_two_pow (hcwBounds a.val a.isLt) (hcwBounds b.val b.isLt)
      have hcm_eq : cwT.getD 0 a.val ^^^ cwT.getD 0 b.val = clMask :=
        vecOfMask_inj hlt_xor hcl_lt hmask_xor
      by_cases hcl0 : clMask = 0
      · rw [hcl0] at hcm_eq
        rcases Nat.lt_trichotomy a.val b.val with hlt | heqv | hgt
        · exact hdiff0 a.val b.val hlt b.isLt hcm_eq
        · exact hab (Fin.ext heqv)
        · rw [Nat.xor_comm] at hcm_eq
          exact hdiff0 b.val a.val hgt a.isLt hcm_eq
      · rw [if_pos hcl0] at hE
        have hdiff_cl := diffBitmap_sound K fuelK hK cwT clMask hE
        rcases Nat.lt_trichotomy a.val b.val with hlt | heqv | hgt
        · exact hdiff_cl a.val b.val hlt b.isLt hcm_eq
        · exact hab (Fin.ext heqv)
        · rw [Nat.xor_comm] at hcm_eq
          exact hdiff_cl b.val a.val hgt a.isLt hcm_eq
    · intro hcl_zero a b
      have hcl_mask0 : clMask = 0 := by
        apply vecOfMask_inj hcl_lt (Nat.pow_pos (by decide))
        rw [hcl_vec, vecOfMask_zero]
        funext i; exact hcl_zero i
      rw [if_neg (by omega : ¬ clMask ≠ 0)] at hE
      have hpar := of_checkDiagHyperplane n K fuelK cwT (prefixMask E.x n (Nat.le_refl n)) hE a b
      have hux : E.x = vecOfMask n (prefixMask E.x n (Nat.le_refl n)) := (vecOfMask_prefixMask E.x).symm
      rw [hux]
      change f2Dot (vecOfMask n (cwT.getD 0 a.val)) _ = f2Dot (vecOfMask n (cwT.getD 0 b.val)) _
      rw [f2Dot_vecOfMask_eq_maskParity, f2Dot_vecOfMask_eq_maskParity]
      exact hpar
  exact ⟨hvalid, cws_knill_laflamme _ _ hvalid⟩

/-- Weight-`d` undetected error witness (`¬ IsValidCWSCode (d + 1)`): certifies sharpness `d_actual ≤ d`. -/
def checkCWSWitness (n K d : Nat) (gT cwT : Braun Nat) (aIdx bIdx uMask vMask : Nat) (fuelN : Nat) : Bool :=
  let gBounds := allRange (fun i => decide (gT.getD 0 i < 2 ^ n)) fuelN 0 n
  let wt := sumRangeNat (fun i => if uMask.testBit i || vMask.testBit i then 1 else 0) fuelN 0 n
  let rec clLoop : Nat → Nat → Nat
    | 0, acc => acc
    | m + 1, acc => clLoop m (if uMask.testBit m then acc ^^^ gT.getD 0 m else acc)
  let clMask := vMask ^^^ clLoop n 0
  gBounds && decide (uMask < 2 ^ n) && decide (vMask < 2 ^ n) &&
  decide (wt = d) && decide (aIdx < K) && decide (bIdx < K) && decide (1 ≤ d) &&
  (if clMask ≠ 0 then
    decide (aIdx ≠ bIdx) && decide ((cwT.getD 0 aIdx ^^^ cwT.getD 0 bIdx) = clMask)
   else
    decide (maskParityFp2 n (cwT.getD 0 aIdx &&& uMask) ≠
            maskParityFp2 n (cwT.getD 0 bIdx &&& uMask)))

theorem clLoop_eq_prefixClMask {n : Nat} (gT : Braun Nat) (uMask : Nat) :
    ∀ (m : Nat) (hm : m ≤ n) (acc : Nat),
      checkCWSWitness.clLoop gT uMask m acc =
      acc ^^^ prefixClMask gT ⟨vecOfMask n uMask, vecOfMask n 0⟩ m hm := by
  intro m
  induction m with
  | zero => intro _ acc; simp [checkCWSWitness.clLoop, prefixClMask]
  | succ m ih =>
    intro hm acc
    simp only [checkCWSWitness.clLoop, ih (by omega), prefixClMask]
    have hx : (if (vecOfMask n uMask ⟨m, hm⟩ == 1) = true then gT.getD 0 m else 0) =
              (if uMask.testBit m then gT.getD 0 m else 0) := by
      simp only [vecOfMask]
      by_cases htb : uMask.testBit m = true
      · have h1 : ((1 : Fp 2) == 1) = true := rfl; simp [htb, h1]
      · have h0 : ((0 : Fp 2) == 1) = false := rfl; simp [htb, h0]
    have hz : (if (vecOfMask n 0 ⟨m, hm⟩ == 1) = true then 2 ^ m else 0) = 0 := by
      rw [vecOfMask_zero]
      have h0 : ((0 : Fp 2) == 1) = false := rfl
      simp [h0]
    rw [hx, hz, Nat.xor_zero]
    by_cases htb : uMask.testBit m = true
    · simp only [htb, ↓reduceIte]
      rw [Nat.xor_assoc, Nat.xor_comm (gT.getD 0 m) _, ← Nat.xor_assoc]
    · simp [htb]

theorem cws_witness_of_check (n K d : Nat) (gT cwT : Braun Nat) (aIdx bIdx uMask vMask : Nat)
    (fuelN : Nat) (hfuelN : n ≤ 2 ^ fuelN)
    (hsimple : IsSimpleGraph (graphOfMasks n gT))
    (hcheck : checkCWSWitness n K d gT cwT aIdx bIdx uMask vMask fuelN = true) :
    ¬ IsValidCWSCode (d + 1) (graphOfMasks n gT) (codewordsOfMasks n K cwT) := by
  intro hvalid
  unfold checkCWSWitness at hcheck
  simp only [Bool.and_eq_true] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨⟨hgB, hu⟩, hv⟩, hwt⟩, ha⟩, hb⟩, hd1⟩, hfail⟩ := hcheck
  have hgBounds : ∀ i, i < n → gT.getD 0 i < 2 ^ n :=
    fun i hi => of_decide_eq_true (forall_lt_of_allRange _ fuelN n hgB i hi)
  let E : SympVec (Fp 2) n := ⟨vecOfMask n uMask, vecOfMask n vMask⟩
  have hE_wt : sympWeight E = d := by
    rw [← of_decide_eq_true hwt, sumRangeNat_eq _ fuelN 0 n hfuelN]
    clear hfail
    let g := fun i => if uMask.testBit i || vMask.testBit i then 1 else 0
    have hlin : ∀ (m : Nat) (hm : m ≤ n),
        linSumNat g 0 m =
        sympWeight (⟨fun i : Fin m => vecOfMask n uMask ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩,
                     fun i : Fin m => vecOfMask n vMask ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩⟩ : SympVec (Fp 2) m) := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        simp only [linSumNat, Nat.zero_add, sympWeight]
        rw [ih (by omega)]
        congr 1
        dsimp only [g, coordWeight, vecOfMask]
        cases hu' : uMask.testBit m <;> cases hv' : vMask.testBit m <;> simp <;> decide
    exact (hlin n (Nat.le_refl n)).symm
  have haK : aIdx < K := of_decide_eq_true ha
  have hbK : bIdx < K := of_decide_eq_true hb
  have hd_pos : 1 ≤ d := of_decide_eq_true hd1
  let clMask := vMask ^^^ checkCWSWitness.clLoop gT uMask n 0
  have hcl_mask_eq : vecOfMask n clMask = classicalizeError (graphOfMasks n gT) E := by
    have hcl_step := clLoop_eq_prefixClMask gT uMask n (Nat.le_refl n) 0
    rw [Nat.zero_xor] at hcl_step
    have hcl_E : vecOfMask n clMask =
        (fun i : Fin n => vecOfMask n vMask i +
          classicalizeError (graphOfMasks n gT) ⟨vecOfMask n uMask, vecOfMask n 0⟩ i) := by
      funext i
      show vecOfMask n (vMask ^^^ checkCWSWitness.clLoop gT uMask n 0) i = _
      rw [vecOfMask_xor, hcl_step, vecOfMask_prefixClMask gT hsimple.2 ⟨vecOfMask n uMask, vecOfMask n 0⟩]
    rw [hcl_E]
    funext i
    unfold classicalizeError f2MatVec
    simp [E, vecOfMask_zero, QField.zero_add]
  obtain ⟨_, _, herrors⟩ := hvalid
  obtain ⟨hoff, hdiag⟩ := herrors E (by omega) (by omega)
  by_cases hcl0 : clMask ≠ 0
  · rw [if_pos hcl0, Bool.and_eq_true] at hfail
    have hab : (⟨aIdx, haK⟩ : Fin K) ≠ ⟨bIdx, hbK⟩ := by
      intro heq; exact of_decide_eq_true hfail.1 (congrArg Fin.val heq)
    apply hoff ⟨aIdx, haK⟩ ⟨bIdx, hbK⟩ hab
    rw [← hcl_mask_eq]
    funext i
    change vecOfMask n (cwT.getD 0 aIdx) i + vecOfMask n (cwT.getD 0 bIdx) i = vecOfMask n clMask i
    rw [← vecOfMask_xor, of_decide_eq_true hfail.2]
  · rw [if_neg hcl0] at hfail
    have hcl_eq0 : clMask = 0 := by omega
    have hcl_zero : ∀ i : Fin n, classicalizeError (graphOfMasks n gT) E i = 0 := by
      intro i; rw [← hcl_mask_eq, hcl_eq0, vecOfMask_zero]
    have hpar := hdiag hcl_zero ⟨aIdx, haK⟩ ⟨bIdx, hbK⟩
    change f2Dot (vecOfMask n (cwT.getD 0 aIdx)) (vecOfMask n uMask) =
           f2Dot (vecOfMask n (cwT.getD 0 bIdx)) (vecOfMask n uMask) at hpar
    rw [f2Dot_vecOfMask_eq_maskParity, f2Dot_vecOfMask_eq_maskParity] at hpar
    exact of_decide_eq_true hfail hpar

end QecCert

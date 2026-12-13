import QecCert.Symplectic
import QecCert.FarkasAndLDLT

/-!
# Reflection Core: balanced trees and `O(log N)`-depth iterators

Pure-kernel (`decide +kernel`) certificate checking needs shallow recursion: unary recursion
over a 200-element list already exceeds the kernel's recursion depth. This file supplies

* `Braun α`: a balanced binary radix tree with `O(log N)`-depth lookup `getD`,
* `allRange P fuel start len`: an `O(log len)`-depth bounded universal quantifier, with soundness
  `of_allRange` that holds for *every* `fuel` (insufficient fuel only makes the check fail),
* `sumRangeInt / sumRangeNat / sumRangeField`: `O(log len)`-depth range sums, proven equal to the
  obvious linear sums (`linSum*`) and to `finSum`.

Everything here is proven with zero `sorry`, zero custom axioms and zero `native_decide`.
-/

namespace QecCert

/-! ## 1. Balanced binary radix (Braun) trees -/

/-- Balanced binary radix (Braun) tree. Index `0` is the root, index `2k + 1` is index `k` of `left`,
    index `2k + 2` is index `k` of `right`, so lookups recurse at most `⌈log₂ (N + 1)⌉` times. -/
inductive Braun (α : Type) where
  | empty : Braun α
  | node : α → Braun α → Braun α → Braun α
  deriving Repr

namespace Braun

/-- Lookup with default value `d` for missing indices. -/
def getD {α : Type} (d : α) : Braun α → Nat → α
  | .empty, _ => d
  | .node v l r, i =>
    if i = 0 then v
    else if i % 2 = 1 then getD d l (i / 2)
    else getD d r ((i - 1) / 2)

end Braun

/-! ## 2. `O(log N)`-depth bounded universal quantifier -/

/-- `allRange P fuel start len` checks `P k` for every `k ∈ [start, start + len)` by balanced
    bisection. If `fuel` runs out on a range of length `≥ 2` it returns `false`, so a `true`
    answer is sound for every `fuel` (see `of_allRange`). -/
def allRange (P : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, start, len =>
    if len = 0 then true
    else if len = 1 then P start
    else false
  | fuel + 1, start, len =>
    if len = 0 then true
    else if len = 1 then P start
    else allRange P fuel start (len / 2) && allRange P fuel (start + len / 2) (len - len / 2)

theorem of_allRange (P : Nat → Bool) :
    ∀ (fuel start len : Nat), allRange P fuel start len = true →
      ∀ k : Nat, start ≤ k → k < start + len → P k = true
  | 0, start, len, h, k, hlo, hhi => by
    unfold allRange at h
    by_cases h0 : len = 0
    · omega
    · rw [if_neg h0] at h
      by_cases h1 : len = 1
      · rw [if_pos h1] at h
        have hk : k = start := by omega
        rw [hk]; exact h
      · rw [if_neg h1] at h
        exact absurd h (by simp)
  | fuel + 1, start, len, h, k, hlo, hhi => by
    unfold allRange at h
    by_cases h0 : len = 0
    · omega
    · rw [if_neg h0] at h
      by_cases h1 : len = 1
      · rw [if_pos h1] at h
        have hk : k = start := by omega
        rw [hk]; exact h
      · rw [if_neg h1, Bool.and_eq_true] at h
        by_cases hk : k < start + len / 2
        · exact of_allRange P fuel start (len / 2) h.1 k hlo hk
        · exact of_allRange P fuel (start + len / 2) (len - len / 2) h.2 k (by omega) (by omega)

/-- Convenience form: from a `true` check over `[0, m)` with a `Nat`-indexed predicate. -/
theorem forall_lt_of_allRange (P : Nat → Bool) (fuel m : Nat)
    (h : allRange P fuel 0 m = true) : ∀ k : Nat, k < m → P k = true :=
  fun k hk => of_allRange P fuel 0 m h k (Nat.zero_le _) (by omega)

/-- Glue two adjacent verified ranges. -/
theorem range_glue {Q : Nat → Prop} {a b c : Nat}
    (h1 : ∀ k, a ≤ k → k < b → Q k) (h2 : ∀ k, b ≤ k → k < c → Q k) :
    ∀ k, a ≤ k → k < c → Q k := by
  intro k hak hkc
  by_cases hkb : k < b
  · exact h1 k hak hkb
  · exact h2 k (by omega) hkc

/-- Completeness of `allRange` when `len ≤ 2 ^ fuel`. -/
theorem allRange_of_forall (P : Nat → Bool) :
    ∀ (fuel start len : Nat), len ≤ 2 ^ fuel →
      (∀ k, start ≤ k → k < start + len → P k = true) →
      allRange P fuel start len = true
  | 0, start, len, hle, h => by
    have hp : 2 ^ 0 = 1 := rfl
    rw [hp] at hle
    unfold allRange
    by_cases h0 : len = 0
    · simp [h0]
    · have h1 : len = 1 := by omega
      simp [h1]
      exact h start (Nat.le_refl _) (by omega)
  | fuel + 1, start, len, hle, h => by
    have hp : 2 ^ (fuel + 1) = 2 ^ fuel + 2 ^ fuel := by rw [Nat.pow_succ]; omega
    unfold allRange
    by_cases h0 : len = 0
    · simp [h0]
    · by_cases h1 : len = 1
      · simp [h1]
        exact h start (Nat.le_refl _) (by omega)
      · rw [if_neg h0, if_neg h1, Bool.and_eq_true]
        refine ⟨allRange_of_forall P fuel start (len / 2) (by omega)
                  (fun k hlo hhi => h k hlo (by omega)),
                allRange_of_forall P fuel (start + len / 2) (len - len / 2) (by omega)
                  (fun k hlo hhi => h k (by omega) (by omega))⟩

/-- A sufficient fuel for `allRange` / `sumRange*` on ranges of length `≤ 2 ^ fuel`. -/
theorem pow_two_succ (f : Nat) : 2 ^ (f + 1) = 2 ^ f + 2 ^ f := by
  rw [Nat.pow_succ]; omega

/-! ## 3. Linear sums and their `O(log N)`-depth balanced counterparts -/

section IntSums

/-- Linear integer sum `∑_{t < len} g (start + t)`. -/
def linSumInt (g : Nat → Int) (start : Nat) : Nat → Int
  | 0 => 0
  | n + 1 => linSumInt g start n + g (start + n)

theorem linSumInt_append (g : Nat → Int) (start a : Nat) :
    ∀ b : Nat, linSumInt g start (a + b) = linSumInt g start a + linSumInt g (start + a) b
  | 0 => by simp [linSumInt]
  | b + 1 => by
    rw [← Nat.add_assoc, linSumInt, linSumInt_append g start a b, linSumInt,
        Int.add_assoc, Nat.add_assoc]

theorem linSumInt_congr (g h : Nat → Int) (start : Nat) :
    ∀ len : Nat, (∀ t, t < len → g (start + t) = h (start + t)) →
      linSumInt g start len = linSumInt h start len
  | 0, _ => rfl
  | len + 1, hgh => by
    simp only [linSumInt]
    rw [linSumInt_congr g h start len (fun t ht => hgh t (by omega)), hgh len (by omega)]

/-- Balanced integer range sum. -/
def sumRangeInt (g : Nat → Int) : Nat → Nat → Nat → Int
  | 0, start, len => if len = 0 then 0 else g start
  | fuel + 1, start, len =>
    if len = 0 then 0
    else if len = 1 then g start
    else sumRangeInt g fuel start (len / 2) + sumRangeInt g fuel (start + len / 2) (len - len / 2)

theorem sumRangeInt_eq (g : Nat → Int) :
    ∀ (fuel start len : Nat), len ≤ 2 ^ fuel →
      sumRangeInt g fuel start len = linSumInt g start len
  | 0, start, len, hle => by
    have hp : 2 ^ 0 = 1 := rfl
    rw [hp] at hle
    unfold sumRangeInt
    by_cases h0 : len = 0
    · subst h0; rfl
    · have h1 : len = 1 := by omega
      subst h1; simp [linSumInt]
  | fuel + 1, start, len, hle => by
    have hp := pow_two_succ fuel
    unfold sumRangeInt
    by_cases h0 : len = 0
    · subst h0; rfl
    · rw [if_neg h0]
      by_cases h1 : len = 1
      · subst h1; simp [linSumInt]
      · rw [if_neg h1,
            sumRangeInt_eq g fuel start (len / 2) (by omega),
            sumRangeInt_eq g fuel (start + len / 2) (len - len / 2) (by omega),
            ← linSumInt_append]
        congr 1; omega

end IntSums

section NatSums

def linSumNat (g : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => linSumNat g start n + g (start + n)

theorem linSumNat_append (g : Nat → Nat) (start a : Nat) :
    ∀ b : Nat, linSumNat g start (a + b) = linSumNat g start a + linSumNat g (start + a) b
  | 0 => by simp [linSumNat]
  | b + 1 => by
    rw [← Nat.add_assoc, linSumNat, linSumNat_append g start a b, linSumNat,
        Nat.add_assoc, Nat.add_assoc]

def sumRangeNat (g : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, start, len => if len = 0 then 0 else g start
  | fuel + 1, start, len =>
    if len = 0 then 0
    else if len = 1 then g start
    else sumRangeNat g fuel start (len / 2) + sumRangeNat g fuel (start + len / 2) (len - len / 2)

theorem sumRangeNat_eq (g : Nat → Nat) :
    ∀ (fuel start len : Nat), len ≤ 2 ^ fuel →
      sumRangeNat g fuel start len = linSumNat g start len
  | 0, start, len, hle => by
    have hp : 2 ^ 0 = 1 := rfl
    rw [hp] at hle
    unfold sumRangeNat
    by_cases h0 : len = 0
    · subst h0; rfl
    · have h1 : len = 1 := by omega
      subst h1; simp [linSumNat]
  | fuel + 1, start, len, hle => by
    have hp := pow_two_succ fuel
    unfold sumRangeNat
    by_cases h0 : len = 0
    · subst h0; rfl
    · rw [if_neg h0]
      by_cases h1 : len = 1
      · subst h1; simp [linSumNat]
      · rw [if_neg h1,
            sumRangeNat_eq g fuel start (len / 2) (by omega),
            sumRangeNat_eq g fuel (start + len / 2) (len - len / 2) (by omega),
            ← linSumNat_append]
        congr 1; omega

end NatSums

section FieldSums

variable {K : Type} [QField K]

def linSumField (g : Nat → K) (start : Nat) : Nat → K
  | 0 => 0
  | n + 1 => linSumField g start n + g (start + n)

theorem linSumField_append (g : Nat → K) (start a : Nat) :
    ∀ b : Nat, linSumField g start (a + b) = linSumField g start a + linSumField g (start + a) b
  | 0 => by simp only [linSumField, Nat.add_zero]; exact (QField.add_zero _).symm
  | b + 1 => by
    rw [← Nat.add_assoc, linSumField, linSumField_append g start a b, linSumField,
        QField.add_assoc, Nat.add_assoc]

def sumRangeField (g : Nat → K) : Nat → Nat → Nat → K
  | 0, start, len => if len = 0 then 0 else g start
  | fuel + 1, start, len =>
    if len = 0 then 0
    else if len = 1 then g start
    else sumRangeField g fuel start (len / 2) + sumRangeField g fuel (start + len / 2) (len - len / 2)

theorem linSumField_one (g : Nat → K) (start : Nat) : linSumField g start 1 = g start := by
  simp only [linSumField, Nat.add_zero]
  exact QField.zero_add _

theorem sumRangeField_eq (g : Nat → K) :
    ∀ (fuel start len : Nat), len ≤ 2 ^ fuel →
      sumRangeField g fuel start len = linSumField g start len
  | 0, start, len, hle => by
    have hp : 2 ^ 0 = 1 := rfl
    rw [hp] at hle
    unfold sumRangeField
    by_cases h0 : len = 0
    · subst h0; rfl
    · have h1 : len = 1 := by omega
      subst h1; rw [if_neg (by decide)]; exact (linSumField_one g start).symm
  | fuel + 1, start, len, hle => by
    have hp := pow_two_succ fuel
    unfold sumRangeField
    by_cases h0 : len = 0
    · subst h0; rfl
    · rw [if_neg h0]
      by_cases h1 : len = 1
      · subst h1; rw [if_pos rfl]; exact (linSumField_one g start).symm
      · rw [if_neg h1,
            sumRangeField_eq g fuel start (len / 2) (by omega),
            sumRangeField_eq g fuel (start + len / 2) (len - len / 2) (by omega),
            ← linSumField_append]
        congr 1; omega

theorem finSum_eq_linSumField :
    {m : Nat} → (f : Fin m → K) → (g : Nat → K) →
    (∀ i : Fin m, f i = g i.val) → finSum f = linSumField g 0 m
  | 0, _, _, _ => rfl
  | m + 1, f, g, hfg => by
    simp only [finSum, linSumField, Nat.zero_add]
    rw [finSum_eq_linSumField (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) g
          (fun i => hfg ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
        hfg ⟨m, Nat.lt_succ_self m⟩]

theorem finSum_eq_sumRangeField {m : Nat} (f : Fin m → K) (g : Nat → K) (fuel : Nat)
    (hle : m ≤ 2 ^ fuel) (hfg : ∀ i : Fin m, f i = g i.val) :
    finSum f = sumRangeField g fuel 0 m := by
  rw [finSum_eq_linSumField f g hfg, sumRangeField_eq g fuel 0 m hle]

end FieldSums

/-! ## 4. Casting integer sums into `ℚ` -/

theorem ofInt_linSumInt (g : Nat → Int) (start : Nat) :
    ∀ len : Nat, QRat.ofInt (linSumInt g start len) =
      linSumField (fun t => QRat.ofInt (g t)) start len
  | 0 => rfl
  | len + 1 => by
    simp only [linSumInt, linSumField]
    rw [QRat.ofInt_add, ofInt_linSumInt g start len]

theorem finSum_ofInt {m : Nat} (f : Fin m → Int) (g : Nat → Int)
    (hfg : ∀ i : Fin m, f i = g i.val) :
    finSum (fun i => QRat.ofInt (f i)) = QRat.ofInt (linSumInt g 0 m) := by
  rw [ofInt_linSumInt]
  exact finSum_eq_linSumField _ _ (fun i => by rw [hfg i])

theorem mk_linSumInt (d : Nat) (hd : 0 < d) (g : Nat → Int) (start : Nat) :
    ∀ len : Nat, QRat.mk (linSumInt g start len) d hd =
      linSumField (fun t => QRat.mk (g t) d hd) start len
  | 0 => QRat.mk_zero d hd
  | len + 1 => by
    simp only [linSumInt, linSumField]
    rw [← QRat.mk_add_same, mk_linSumInt d hd g start len]

theorem finSum_mk {m : Nat} (d : Nat) (hd : 0 < d) (f : Fin m → Int) (g : Nat → Int)
    (hfg : ∀ i : Fin m, f i = g i.val) :
    finSum (fun i => QRat.mk (f i) d hd) = QRat.mk (linSumInt g 0 m) d hd := by
  rw [mk_linSumInt]
  exact finSum_eq_linSumField _ _ (fun i => by rw [hfg i])

/-! ## 5. Exact reduced-fraction arithmetic (`RatPair := Int × Nat`) for large `LDLᵀ` & SDP sums -/

abbrev RatPair := Int × Nat

def safePos (n : Nat) : Nat := if n = 0 then 1 else n

theorem safePos_pos (n : Nat) : 0 < safePos n := by
  unfold safePos
  split
  · exact Nat.zero_lt_one
  · exact Nat.pos_of_ne_zero (by assumption)

def rNorm (n : Int) (d : Nat) : RatPair :=
  let d1 := safePos d
  let g := Nat.gcd n.natAbs d1
  (n / (g : Int), d1 / g)

def rAdd (a b : RatPair) : RatPair :=
  let da := safePos a.2
  let db := safePos b.2
  let g := Nat.gcd da db
  let da' := da / g
  let db' := db / g
  rNorm (a.1 * (db' : Int) + b.1 * (da' : Int)) (da' * db)

def rMul (a b : RatPair) : RatPair :=
  rNorm (a.1 * b.1) (safePos a.2 * safePos b.2)

def rEq (a b : RatPair) : Bool :=
  decide (a.1 * (safePos b.2 : Int) = b.1 * (safePos a.2 : Int))

def ratToQ (a : RatPair) : ℚ :=
  QRat.mk a.1 (safePos a.2) (safePos_pos a.2)

theorem ratToQ_zero : ratToQ (0, 1) = (0 : ℚ) := by
  unfold ratToQ
  show QRat.mk 0 (safePos 1) _ = 0
  rw [QRat.mk_zero]

theorem ratToQ_rNorm (n : Int) (d : Nat) :
    ratToQ (rNorm n d) = QRat.mk n (safePos d) (safePos_pos d) := by
  unfold rNorm ratToQ
  dsimp only
  let d1 := safePos d
  let g := Nat.gcd n.natAbs d1
  have hd1 : 0 < d1 := safePos_pos d
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hd1
  have hgd : g ∣ d1 := Nat.gcd_dvd_right _ _
  have hgn : (g : Int) ∣ n := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  have hdiv_d : (d1 / g) * g = d1 := Nat.div_mul_cancel hgd
  have hpos_d : 0 < d1 / g := Nat.pos_of_ne_zero (fun hz => by rw [hz, Nat.zero_mul] at hdiv_d; omega)
  have hsafe : safePos (d1 / g) = d1 / g := if_neg (Nat.ne_of_gt hpos_d)
  apply Quotient.sound
  show PreRat.Rel _ _
  unfold PreRat.Rel
  dsimp only
  have hmulI : ((d1 / g : Nat) : Int) * (g : Int) = (d1 : Int) := by
    have : (((d1 / g) * g : Nat) : Int) = (d1 : Int) := congrArg Int.ofNat hdiv_d
    rw [Int.ofNat_mul] at this
    exact this
  have hdivI : (n / (g : Int)) * (g : Int) = n := Int.ediv_mul_cancel hgn
  have h1 : (n / (g : Int)) * (d1 : Int) = n * ((d1 / g : Nat) : Int) := by
    calc (n / (g : Int)) * (d1 : Int)
      _ = (n / (g : Int)) * (((d1 / g : Nat) : Int) * (g : Int)) := by rw [hmulI]
      _ = ((n / (g : Int)) * (g : Int)) * ((d1 / g : Nat) : Int) := by
          rw [Int.mul_comm ((d1 / g : Nat) : Int) (g : Int), Int.mul_assoc]
      _ = n * ((d1 / g : Nat) : Int) := by rw [hdivI]
  calc (n / (g : Int)) * (d1 : Int)
    _ = n * ((d1 / g : Nat) : Int) := h1
    _ = n * (safePos (d1 / g) : Int) := by rw [hsafe]

theorem ratToQ_rAdd (a b : RatPair) : ratToQ (rAdd a b) = ratToQ a + ratToQ b := by
  unfold rAdd
  dsimp only
  let da := safePos a.2
  let db := safePos b.2
  let g := Nat.gcd da db
  have hda : 0 < da := safePos_pos a.2
  have hdb : 0 < db := safePos_pos b.2
  have hga : g ∣ da := Nat.gcd_dvd_left _ _
  have hgb : g ∣ db := Nat.gcd_dvd_right _ _
  have hda_mul : (da / g) * g = da := Nat.div_mul_cancel hga
  have hdb_mul : (db / g) * g = db := Nat.div_mul_cancel hgb
  have hpos_da' : 0 < da / g := Nat.pos_of_ne_zero (fun hz => by rw [hz, Nat.zero_mul] at hda_mul; omega)
  have hden : 0 < (da / g) * db := Nat.mul_pos hpos_da' hdb
  have hsafe : safePos ((da / g) * db) = (da / g) * db := if_neg (Nat.ne_of_gt hden)
  rw [ratToQ_rNorm]
  unfold ratToQ
  have h1 : QRat.mk a.1 da hda =
      QRat.mk (a.1 * ((db / g : Nat) : Int)) ((da / g) * db) hden := by
    apply Quotient.sound
    show PreRat.Rel _ _
    unfold PreRat.Rel
    dsimp only
    have hmul_a : ((da / g : Nat) : Int) * (g : Int) = (da : Int) := by
      have : (((da / g) * g : Nat) : Int) = (da : Int) := congrArg Int.ofNat hda_mul
      rw [Int.ofNat_mul] at this; exact this
    have hmul_b : ((db / g : Nat) : Int) * (g : Int) = (db : Int) := by
      have : (((db / g) * g : Nat) : Int) = (db : Int) := congrArg Int.ofNat hdb_mul
      rw [Int.ofNat_mul] at this; exact this
    rw [Int.ofNat_mul]
    calc a.1 * (((da / g : Nat) : Int) * (db : Int))
      _ = a.1 * (((da / g : Nat) : Int) * (((db / g : Nat) : Int) * (g : Int))) := by rw [hmul_b]
      _ = (a.1 * ((db / g : Nat) : Int)) * (((da / g : Nat) : Int) * (g : Int)) := by
          rw [← Int.mul_assoc ((da / g : Nat) : Int) ((db / g : Nat) : Int),
              Int.mul_comm ((da / g : Nat) : Int) ((db / g : Nat) : Int),
              Int.mul_assoc ((db / g : Nat) : Int) ((da / g : Nat) : Int) (g : Int),
              ← Int.mul_assoc a.1 ((db / g : Nat) : Int)]
      _ = (a.1 * ((db / g : Nat) : Int)) * (da : Int) := by rw [hmul_a]
  have h2 : QRat.mk b.1 db hdb =
      QRat.mk (b.1 * ((da / g : Nat) : Int)) ((da / g) * db) hden := by
    apply Quotient.sound
    show PreRat.Rel _ _
    unfold PreRat.Rel
    dsimp only
    have hmul_a : ((da / g : Nat) : Int) * (g : Int) = (da : Int) := by
      have : (((da / g) * g : Nat) : Int) = (da : Int) := congrArg Int.ofNat hda_mul
      rw [Int.ofNat_mul] at this; exact this
    have hmul_b : ((db / g : Nat) : Int) * (g : Int) = (db : Int) := by
      have : (((db / g) * g : Nat) : Int) = (db : Int) := congrArg Int.ofNat hdb_mul
      rw [Int.ofNat_mul] at this; exact this
    rw [Int.ofNat_mul]
    calc b.1 * (((da / g : Nat) : Int) * (db : Int))
      _ = b.1 * (((da / g : Nat) : Int) * (((db / g : Nat) : Int) * (g : Int))) := by rw [hmul_b]
      _ = (b.1 * ((da / g : Nat) : Int)) * (((db / g : Nat) : Int) * (g : Int)) := by
          rw [← Int.mul_assoc b.1]
      _ = (b.1 * ((da / g : Nat) : Int)) * (db : Int) := by rw [hmul_b]
  have hmk : QRat.mk (a.1 * ((db / g : Nat) : Int) + b.1 * ((da / g : Nat) : Int))
      (safePos ((da / g) * db)) (safePos_pos ((da / g) * db)) =
      QRat.mk (a.1 * ((db / g : Nat) : Int) + b.1 * ((da / g : Nat) : Int))
      ((da / g) * db) hden := by
    apply Quotient.sound; show PreRat.Rel _ _; unfold PreRat.Rel; simp [hsafe]
  rw [hmk, ← QRat.mk_add_same, ← h1, ← h2]

theorem ratToQ_rMul (a b : RatPair) : ratToQ (rMul a b) = ratToQ a * ratToQ b := by
  unfold rMul
  rw [ratToQ_rNorm]
  have hden : 0 < safePos a.2 * safePos b.2 := Nat.mul_pos (safePos_pos a.2) (safePos_pos b.2)
  have hsafe : safePos (safePos a.2 * safePos b.2) = safePos a.2 * safePos b.2 :=
    if_neg (Nat.ne_of_gt hden)
  have hmk : QRat.mk (a.1 * b.1) (safePos (safePos a.2 * safePos b.2))
      (safePos_pos (safePos a.2 * safePos b.2)) =
      QRat.mk (a.1 * b.1) (safePos a.2 * safePos b.2) hden := by
    apply Quotient.sound; show PreRat.Rel _ _; unfold PreRat.Rel; simp [hsafe]
  rw [hmk]
  exact (QRat.mk_mul a.1 b.1 (safePos a.2) (safePos b.2) (safePos_pos a.2) (safePos_pos b.2)).symm

theorem ratToQ_of_rEq {a b : RatPair} (h : rEq a b = true) : ratToQ a = ratToQ b := by
  unfold rEq at h
  apply Quotient.sound
  show PreRat.Rel _ _
  unfold PreRat.Rel
  exact of_decide_eq_true h

def linSumRat (g : Nat → RatPair) (start : Nat) : Nat → RatPair
  | 0 => (0, 1)
  | len + 1 => rAdd (linSumRat g start len) (g (start + len))

def sumRangeRat (g : Nat → RatPair) : Nat → Nat → Nat → RatPair
  | 0, start, len =>
    if len = 0 then (0, 1)
    else if len = 1 then g start
    else (0, 1)
  | fuel + 1, start, len =>
    if len = 0 then (0, 1)
    else if len = 1 then g start
    else rAdd (sumRangeRat g fuel start (len / 2)) (sumRangeRat g fuel (start + len / 2) (len - len / 2))

theorem ratToQ_linSumRat (g : Nat → RatPair) (start : Nat) :
    ∀ len : Nat, ratToQ (linSumRat g start len) = linSumField (fun t => ratToQ (g t)) start len
  | 0 => ratToQ_zero
  | len + 1 => by
    simp only [linSumRat, linSumField]
    rw [ratToQ_rAdd, ratToQ_linSumRat g start len]

theorem ratToQ_sumRangeRat (g : Nat → RatPair) :
    ∀ (fuel start len : Nat), len ≤ 2 ^ fuel →
      ratToQ (sumRangeRat g fuel start len) = sumRangeField (fun t => ratToQ (g t)) fuel start len
  | 0, start, len, hle => by
    have h01 : len = 0 ∨ len = 1 := by simp only [Nat.pow_zero] at hle; omega
    unfold sumRangeRat sumRangeField
    rcases h01 with rfl | rfl
    · exact ratToQ_zero
    · rfl
  | fuel + 1, start, len, hle => by
    have hp := pow_two_succ fuel
    unfold sumRangeRat sumRangeField
    by_cases h0 : len = 0
    · subst h0; exact ratToQ_zero
    · rw [if_neg h0, if_neg h0]
      by_cases h1 : len = 1
      · subst h1; rw [if_pos rfl, if_pos rfl]
      · rw [if_neg h1, if_neg h1, ratToQ_rAdd,
            ratToQ_sumRangeRat g fuel start (len / 2) (by omega),
            ratToQ_sumRangeRat g fuel (start + len / 2) (len - len / 2) (by omega)]

theorem finSum_ratToQ {m : Nat} (f : Fin m → RatPair) (g : Nat → RatPair) (fuel : Nat)
    (hle : m ≤ 2 ^ fuel) (hfg : ∀ i : Fin m, f i = g i.val) :
    finSum (fun i => ratToQ (f i)) = ratToQ (sumRangeRat g fuel 0 m) := by
  rw [ratToQ_sumRangeRat g fuel 0 m hle]
  exact finSum_eq_sumRangeField (fun i => ratToQ (f i)) (fun t => ratToQ (g t)) fuel hle
    (fun i => congrArg ratToQ (hfg i))

end QecCert

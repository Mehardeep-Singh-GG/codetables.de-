/-
  QecCert/Symplectic.lean
  Self-contained formalization of finite fields F_p (p ∈ {2, 3, 5, 7}) and F_4,
  symplectic & trace-symplectic bilinear forms, stabilizer code predicates
  (Grassl / codetables.de pure & degenerate conventions), and the exact
  binary Pauli weight-parity homomorphism theorem (Type I / Type II dichotomy).

  Zero external dependencies, zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/

namespace QecCert

/-! ## 1. Constructive Finite Quantifier Decidability over `Fin n` -/

/-- Constructive decision procedure for `∀ i : Fin n, P i` (zero `Classical.choice`). -/
def decForallFin : (n : Nat) → (P : Fin n → Prop) → [∀ i, Decidable (P i)] → Decidable (∀ i : Fin n, P i)
  | 0, _, _ => isTrue (fun i => Fin.elim0 i)
  | n + 1, P, hP =>
    match hP ⟨n, Nat.lt_succ_self n⟩,
          @decForallFin n (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hP _) with
    | isTrue hn, isTrue hinit =>
      isTrue (fun ⟨k, hk⟩ =>
        if h : k = n then by subst h; exact hn
        else hinit ⟨k, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) h⟩)
    | isFalse hn, _ => isFalse (fun hall => hn (hall ⟨n, Nat.lt_succ_self n⟩))
    | _, isFalse hinit => isFalse (fun hall => hinit (fun i => hall ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))

instance instDecidableForallFin (n : Nat) (P : Fin n → Prop) [∀ i, Decidable (P i)] :
    Decidable (∀ i : Fin n, P i) :=
  decForallFin n P

/-- Constructive decision procedure for `∃ i : Fin n, P i` (zero `Classical.choice`). -/
def decExistsFin : (n : Nat) → (P : Fin n → Prop) → [∀ i, Decidable (P i)] → Decidable (∃ i : Fin n, P i)
  | 0, _, _ => isFalse (fun ⟨i, _⟩ => Fin.elim0 i)
  | n + 1, P, hP =>
    match hP ⟨n, Nat.lt_succ_self n⟩,
          @decExistsFin n (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hP _) with
    | isTrue hn, _ => isTrue ⟨⟨n, Nat.lt_succ_self n⟩, hn⟩
    | _, isTrue hex => isTrue (let ⟨i, hi⟩ := hex; ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩)
    | isFalse hn, isFalse hinit =>
      isFalse (fun ⟨⟨k, hk⟩, hPk⟩ =>
        if h : k = n then by subst h; exact hn hPk
        else hinit ⟨⟨k, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) h⟩, hPk⟩)

instance instDecidableExistsFin (n : Nat) (P : Fin n → Prop) [∀ i, Decidable (P i)] :
    Decidable (∃ i : Fin n, P i) :=
  decExistsFin n P

/-! ## 2. Verified Field Typeclass `QField` -/

/-- Multiplicative identity & inverse classes (pure Lean 4, zero Mathlib). -/
class QOne (K : Type) where
  one : K

instance (priority := 100) instOfNat1OfQOne {K : Type} [QOne K] : OfNat K 1 where
  ofNat := QOne.one

class QInv (K : Type) where
  inv : K → K

postfix:max "⁻¹" => QInv.inv

/-- Self-contained commutative field typeclass with all ring and multiplicative inverse axioms. -/
class QField (K : Type) extends Zero K, QOne K, Add K, Sub K, Mul K, Neg K, QInv K where
  decEq : DecidableEq K
  add_assoc : ∀ a b c : K, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : K, a + b = b + a
  zero_add : ∀ a : K, 0 + a = a
  add_zero : ∀ a : K, a + 0 = a
  neg_add_cancel : ∀ a : K, (-a) + a = 0
  sub_eq_add_neg : ∀ a b : K, a - b = a + (-b)
  mul_assoc : ∀ a b c : K, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : K, a * b = b * a
  one_mul : ∀ a : K, 1 * a = a
  mul_one : ∀ a : K, a * 1 = a
  left_distrib : ∀ a b c : K, a * (b + c) = a * b + a * c
  right_distrib : ∀ a b c : K, (a + b) * c = a * c + b * c
  zero_ne_one : (0 : K) ≠ 1
  mul_inv_cancel : ∀ a : K, a ≠ 0 → a * a⁻¹ = 1
  inv_zero : (0 : K)⁻¹ = 0

instance instQFieldDecEq (K : Type) [QField K] : DecidableEq K := QField.decEq

namespace QField

variable {K : Type} [QField K]

theorem add_neg_cancel (a : K) : a + (-a) = 0 := by
  rw [add_comm, neg_add_cancel]

theorem add_left_cancel {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg (fun x => (-a) + x) h
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : b + a = c + a) : b = c := by
  apply add_left_cancel (a := a)
  rw [add_comm a b, add_comm a c]
  exact h

theorem zero_mul (a : K) : (0 : K) * a = 0 := by
  apply add_left_cancel (a := (0 : K) * a)
  rw [← right_distrib, zero_add, add_zero]

theorem mul_zero (a : K) : a * (0 : K) = 0 := by
  rw [mul_comm, zero_mul]

theorem neg_zero : -(0 : K) = 0 := by
  apply add_left_cancel (a := (0 : K))
  rw [add_neg_cancel, add_zero]

theorem neg_neg (a : K) : -(-a) = a := by
  apply add_left_cancel (a := -a)
  rw [add_neg_cancel, neg_add_cancel]

theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by
  apply add_left_cancel (a := a * b)
  rw [← right_distrib, add_neg_cancel, zero_mul, add_neg_cancel]

theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  rw [mul_comm a (-b), neg_mul, mul_comm b a]

theorem neg_add (a b : K) : -(a + b) = (-a) + (-b) := by
  apply add_left_cancel (a := a + b)
  rw [add_neg_cancel]
  symm
  calc (a + b) + ((-a) + (-b))
    _ = ((a + b) + (-b)) + (-a) := by
        rw [add_comm (-a) (-b), ← add_assoc]
    _ = (a + (b + (-b))) + (-a) := by rw [add_assoc a b (-b)]
    _ = (a + 0) + (-a) := by rw [add_neg_cancel]
    _ = a + (-a) := by rw [add_zero]
    _ = 0 := add_neg_cancel a

theorem sub_self (a : K) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

theorem sub_zero (a : K) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

theorem zero_sub (a : K) : 0 - a = -a := by
  rw [sub_eq_add_neg, zero_add]

theorem mul_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem eq_of_sub_eq_zero {a b : K} (h : a - b = 0) : a = b := by
  apply add_right_cancel (a := -b)
  rw [← sub_eq_add_neg, h, add_neg_cancel]

theorem inv_mul_cancel {a : K} (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [mul_comm, mul_inv_cancel a ha]

theorem mul_eq_zero {a b : K} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · apply Or.inr
    have h1 : a⁻¹ * (a * b) = a⁻¹ * 0 := congrArg (fun x => a⁻¹ * x) h
    rw [← mul_assoc, inv_mul_cancel ha, one_mul, mul_zero] at h1
    exact h1

end QField

/-! ## 3. Finite Sums over `Fin n` -/

/-- Exact structural sum `∑_{i : Fin n} f i` over an additive monoid/field. -/
def finSum {α : Type} [Zero α] [Add α] : {n : Nat} → (Fin n → α) → α
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

section FinSumLemmas

variable {K : Type} [QField K]

theorem finSum_zero (n : Nat) : finSum (fun (_ : Fin n) => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih, QField.add_zero]

theorem finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h _), h _]

theorem finSum_add {n : Nat} (f g : Fin n → K) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero =>
    simp only [finSum]
    rw [QField.add_zero]
  | succ n ih =>
    simp only [finSum]
    rw [ih]
    calc (finSum (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
            finSum (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) +
          (f ⟨n, Nat.lt_succ_self n⟩ + g ⟨n, Nat.lt_succ_self n⟩)
      _ = finSum (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
          (finSum (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
           (f ⟨n, Nat.lt_succ_self n⟩ + g ⟨n, Nat.lt_succ_self n⟩)) := by rw [QField.add_assoc]
      _ = finSum (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
          (f ⟨n, Nat.lt_succ_self n⟩ +
           (finSum (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + g ⟨n, Nat.lt_succ_self n⟩)) := by
        rw [← QField.add_assoc (finSum _) (f _) (g _),
            QField.add_comm (finSum _) (f _),
            QField.add_assoc (f _) (finSum _) (g _)]
      _ = (finSum (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩) +
          (finSum (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + g ⟨n, Nat.lt_succ_self n⟩) := by
        rw [← QField.add_assoc]

theorem finSum_neg {n : Nat} (f : Fin n → K) :
    finSum (fun i => -(f i)) = -(finSum f) := by
  induction n with
  | zero =>
    simp only [finSum]
    exact QField.neg_zero.symm
  | succ n ih =>
    simp only [finSum]
    rw [ih, ← QField.neg_add]

theorem finSum_sub {n : Nat} (f g : Fin n → K) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  have h1 : (fun i => f i - g i) = (fun i => f i + -(g i)) := by
    funext i; exact QField.sub_eq_add_neg (f i) (g i)
  rw [h1, finSum_add, finSum_neg, ← QField.sub_eq_add_neg]

theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero =>
    simp only [finSum]
    exact (QField.mul_zero c).symm
  | succ n ih =>
    simp only [finSum]
    rw [ih, ← QField.left_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero =>
    simp only [finSum]
    exact (QField.zero_mul c).symm
  | succ n ih =>
    simp only [finSum]
    rw [ih, ← QField.right_distrib]

theorem finSum_single {n : Nat} (j : Fin n) (c : K) :
    finSum (fun i : Fin n => if i = j then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [finSum]
    by_cases hj : j.val = n
    · have hjeq : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hj
      subst hjeq
      have hzero : finSum (fun i : Fin n =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ then c else 0) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero n
        · intro i
          have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ := by
            intro heq
            have : i.val = n := congrArg Fin.val heq
            exact Nat.ne_of_lt i.isLt this
          simp [hne]
      rw [hzero, if_pos rfl, QField.zero_add]
    · let j' : Fin n := ⟨j.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hj⟩
      have hlast : (if (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = j then c else 0) = 0 := by
        have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ j := by
          intro heq
          exact hj (congrArg Fin.val heq).symm
        simp [hne]
      have hinit : finSum (fun i : Fin n =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = j then c else 0) =
          finSum (fun i : Fin n => if i = j' then c else 0) := by
        apply finSum_congr
        intro i
        by_cases hi : i.val = j.val
        · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = j := Fin.ext hi
          have h2 : i = j' := Fin.ext hi
          rw [if_pos h1, if_pos h2]
        · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ j := fun h => hi (congrArg Fin.val h)
          have h2 : i ≠ j' := fun h => hi (congrArg Fin.val h)
          rw [if_neg h1, if_neg h2]
      rw [hlast, QField.add_zero, hinit, ih j']

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → K) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact (finSum_zero n).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih, ← finSum_add]

end FinSumLemmas

/-! ## 4. Prime Fields `Fp p` ($p \in \{2, 3, 5, 7\}$) and Quaternary Field `F4` ($\mathbb{F}_4$) -/

/-- Exact prime residue field `ℤ / pℤ` for prime `p ≥ 2`. -/
structure Fp (p : Nat) where
  val : Nat
  isLt : val < p
  deriving DecidableEq, Repr

namespace Fp

def toFin {p : Nat} (a : Fp p) : Fin p := ⟨a.val, a.isLt⟩
def ofFin {p : Nat} (a : Fin p) : Fp p := ⟨a.val, a.isLt⟩

instance instDecidableForallFp (p : Nat) (P : Fp p → Prop) [∀ x, Decidable (P x)] :
    Decidable (∀ x : Fp p, P x) :=
  match decForallFin p (fun i => P (ofFin i)) with
  | isTrue h => isTrue (fun ⟨v, hv⟩ => h ⟨v, hv⟩)
  | isFalse h => isFalse (fun hall => h (fun i => hall (ofFin i)))

instance instDecidableExistsFp (p : Nat) (P : Fp p → Prop) [∀ x, Decidable (P x)] :
    Decidable (∃ x : Fp p, P x) :=
  match decExistsFin p (fun i => P (ofFin i)) with
  | isTrue hex => isTrue (let ⟨i, hi⟩ := hex; ⟨ofFin i, hi⟩)
  | isFalse h => isFalse (fun ⟨⟨v, hv⟩, hx⟩ => h ⟨⟨v, hv⟩, hx⟩)

def ofNat (p : Nat) [NeZero p] (n : Nat) : Fp p :=
  ⟨n % p, Nat.mod_lt n (Nat.pos_of_ne_zero (NeZero.ne p))⟩

instance (p : Nat) [NeZero p] (n : Nat) : OfNat (Fp p) n where
  ofNat := ofNat p n

instance (p : Nat) [NeZero p] : Zero (Fp p) := ⟨ofNat p 0⟩
instance (p : Nat) [NeZero p] : QOne (Fp p) := ⟨ofNat p 1⟩

instance (p : Nat) [NeZero p] : Add (Fp p) where
  add a b := ofNat p (a.val + b.val)

instance (p : Nat) [NeZero p] : Neg (Fp p) where
  neg a := ofNat p (p - a.val)

instance (p : Nat) [NeZero p] : Sub (Fp p) where
  sub a b := a + (-b)

instance (p : Nat) [NeZero p] : Mul (Fp p) where
  mul a b := ofNat p (a.val * b.val)

def powMod (p base : Nat) : Nat → Nat
  | 0 => 1 % p
  | e + 1 => (base * powMod p base e) % p

/-- Multiplicative inverse in `Fp p` via Fermat's Little Theorem `a^(p - 2) mod p` (`0⁻¹ = 0`). -/
instance (p : Nat) [NeZero p] : QInv (Fp p) where
  inv a := if a.val == 0 then ofNat p 0 else ofNat p (powMod p a.val (p - 2))

end Fp

instance instQFieldFp2 : QField (Fp 2) where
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

instance instQFieldFp3 : QField (Fp 3) where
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

instance instQFieldFp5 : QField (Fp 5) where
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

instance instQFieldFp7 : QField (Fp 7) where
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

/-- Exact quaternary finite field `𝔽_4 = 𝔽_2[ω] / (ω² + ω + 1)`, represented as `c0 + c1·ω`. -/
structure F4 where
  c0 : Fp 2
  c1 : Fp 2
  deriving DecidableEq, Repr

namespace F4

def zero : F4 := ⟨0, 0⟩
def one  : F4 := ⟨1, 0⟩
def omega : F4 := ⟨0, 1⟩
def omegaSq : F4 := ⟨1, 1⟩

instance : Zero F4 := ⟨zero⟩
instance : QOne F4 := ⟨one⟩
instance : OfNat F4 0 := ⟨zero⟩
instance : OfNat F4 1 := ⟨one⟩

instance : Add F4 where
  add a b := ⟨a.c0 + b.c0, a.c1 + b.c1⟩

instance : Neg F4 where
  neg a := a

instance : Sub F4 where
  sub a b := a + b

instance : Mul F4 where
  mul a b := ⟨a.c0 * b.c0 + a.c1 * b.c1, a.c0 * b.c1 + a.c1 * b.c0 + a.c1 * b.c1⟩

/-- Multiplicative inverse in `𝔽_4` via Frobenius `x⁻¹ = x²` for `x ≠ 0` (`0⁻¹ = 0`). -/
instance : QInv F4 where
  inv a := a * a

/-- Frobenius automorphism `x ↦ x²` on `𝔽_4`. -/
def conj (a : F4) : F4 := a * a

/-- Absolute field trace `Tr_{𝔽_4 / 𝔽_2}(x) = x + x² ∈ 𝔽_2`, equal to `c1`. -/
def trace (a : F4) : Fp 2 := a.c1

def smulF2 (s : Fp 2) (a : F4) : F4 := ⟨s * a.c0, s * a.c1⟩

/-- Encoding `(0,1,2,3) ↦ (0, 1, ω, ω²)` matching `codetables.de` / `GF(4)` bit-pair convention. -/
def ofCode : Fin 4 → F4
  | ⟨0, _⟩ => ⟨0, 0⟩
  | ⟨1, _⟩ => ⟨1, 0⟩
  | ⟨2, _⟩ => ⟨0, 1⟩
  | ⟨3, _⟩ => ⟨1, 1⟩

def toCode (a : F4) : Fin 4 :=
  ⟨a.c0.val + 2 * a.c1.val, by
    have h0 := a.c0.isLt
    have h1 := a.c1.isLt
    omega⟩

theorem ofCode_toCode (a : F4) : ofCode (toCode a) = a := by
  rcases a with ⟨⟨v0, h0⟩, ⟨v1, h1⟩⟩
  match v0, v1 with
  | 0, 0 => rfl
  | 1, 0 => rfl
  | 0, 1 => rfl
  | 1, 1 => rfl
  | v0 + 2, _ => omega
  | _, v1 + 2 => omega

instance instDecidableForallF4 (P : F4 → Prop) [∀ x, Decidable (P x)] :
    Decidable (∀ x : F4, P x) :=
  match decForallFin 4 (fun i => P (ofCode i)) with
  | isTrue h => isTrue (fun x => by rw [← ofCode_toCode x]; exact h (toCode x))
  | isFalse h => isFalse (fun hall => h (fun i => hall (ofCode i)))

instance instDecidableExistsF4 (P : F4 → Prop) [∀ x, Decidable (P x)] :
    Decidable (∃ x : F4, P x) :=
  match decExistsFin 4 (fun i => P (ofCode i)) with
  | isTrue hex => isTrue (let ⟨i, hi⟩ := hex; ⟨ofCode i, hi⟩)
  | isFalse h => isFalse (fun ⟨x, hx⟩ => h ⟨toCode x, by rw [ofCode_toCode x]; exact hx⟩)

theorem omega_minimal_poly : omega * omega + omega + 1 = (0 : F4) := by decide

theorem trace_eq_add_sq (x : F4) : (⟨trace x, 0⟩ : F4) = x + x * x := by
  revert x; decide

end F4

instance instQFieldF4 : QField F4 where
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

/-! ## 5. Trace Extension Interface (`TraceField K F`) -/

/-- Extension field `F / K` of finite degree `deg` equipped with a non-degenerate `K`-linear trace. -/
class TraceField (K : Type) (F : Type) [QField K] [QField F] where
  deg : Nat
  deg_pos : 0 < deg
  smulK : K → F → F
  trace : F → K
  basis : Fin deg → F
  coords : F → Fin deg → K
  dualBasis : Fin deg → F
  smul_add : ∀ (a : K) (x y : F), smulK a (x + y) = smulK a x + smulK a y
  add_smul : ∀ (a b : K) (x : F), smulK (a + b) x = smulK a x + smulK b x
  mul_smul : ∀ (a b : K) (x : F), smulK (a * b) x = smulK a (smulK b x)
  one_smul : ∀ (x : F), smulK 1 x = x
  zero_smul : ∀ (x : F), smulK 0 x = 0
  smul_zero : ∀ (a : K), smulK a 0 = 0
  smul_neg : ∀ (a : K) (x : F), smulK a (-x) = -(smulK a x)
  neg_smul : ∀ (a : K) (x : F), smulK (-a) x = -(smulK a x)
  smul_mul_left : ∀ (a : K) (x y : F), (smulK a x) * y = smulK a (x * y)
  basis_sum : ∀ (x : F), finSum (fun i => smulK (coords x i) (basis i)) = x
  coords_basis : ∀ (c : Fin deg → K) (j : Fin deg),
    coords (finSum (fun i => smulK (c i) (basis i))) j = c j
  trace_add : ∀ (x y : F), trace (x + y) = trace x + trace y
  trace_neg : ∀ (x : F), trace (-x) = -(trace x)
  trace_sub : ∀ (x y : F), trace (x - y) = trace x - trace y
  trace_smul : ∀ (a : K) (x : F), trace (smulK a x) = a * trace x
  trace_zero : trace 0 = 0
  trace_dual : ∀ (i j : Fin deg), trace (basis i * dualBasis j) = if i = j then 1 else 0

/-- Trivial degree-1 trace extension `K / K` for every prime field `K = Fp p`. -/
instance instTraceFieldSelf (K : Type) [QField K] : TraceField K K where
  deg := 1
  deg_pos := Nat.zero_lt_one
  smulK a x := a * x
  trace x := x
  basis _ := 1
  coords x _ := x
  dualBasis _ := 1
  smul_add := QField.left_distrib
  add_smul := QField.right_distrib
  mul_smul := QField.mul_assoc
  one_smul := QField.one_mul
  zero_smul := QField.zero_mul
  smul_zero := QField.mul_zero
  smul_neg := QField.mul_neg
  neg_smul := QField.neg_mul
  smul_mul_left := QField.mul_assoc
  basis_sum x := by
    simp only [finSum]
    rw [QField.zero_add, QField.mul_one]
  coords_basis c j := by
    have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    subst hj
    simp only [finSum]
    rw [QField.zero_add, QField.mul_one]
  trace_add _ _ := rfl
  trace_neg _ := rfl
  trace_sub _ _ := rfl
  trace_smul _ _ := rfl
  trace_zero := rfl
  trace_dual i j := by
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    subst hi; subst hj
    simp [QField.one_mul]

/-- Degree-2 trace extension `𝔽_4 / 𝔽_2` (`Tr(c0 + c1·ω) = c1`, dual basis `{ω², 1}`). -/
instance instTraceFieldF4 : TraceField (Fp 2) F4 where
  deg := 2
  deg_pos := by decide
  smulK := F4.smulF2
  trace := F4.trace
  basis
    | ⟨0, _⟩ => ⟨1, 0⟩
    | ⟨1, _⟩ => ⟨0, 1⟩
  coords x
    | ⟨0, _⟩ => x.c0
    | ⟨1, _⟩ => x.c1
  dualBasis
    | ⟨0, _⟩ => ⟨1, 1⟩
    | ⟨1, _⟩ => ⟨1, 0⟩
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
    have h : ∀ c0 c1 : Fp 2, ∀ j : Fin 2,
      (let f : Fin 2 → Fp 2 := fun i => if i.val = 0 then c0 else c1
       (match j with
        | ⟨0, _⟩ => (finSum (fun i : Fin 2 => F4.smulF2 (f i) (match i with | ⟨0, _⟩ => ⟨1, 0⟩ | ⟨1, _⟩ => ⟨0, 1⟩))).c0
        | ⟨1, _⟩ => (finSum (fun i : Fin 2 => F4.smulF2 (f i) (match i with | ⟨0, _⟩ => ⟨1, 0⟩ | ⟨1, _⟩ => ⟨0, 1⟩))).c1)
       = f j) := by decide
    have h1 := h (c ⟨0, by decide⟩) (c ⟨1, by decide⟩) j
    simp only [finSum] at h1 ⊢
    rcases j with ⟨jv, hj⟩
    match jv with
    | 0 => exact h1
    | 1 => exact h1
    | m + 2 => omega
  trace_add := by decide
  trace_neg := by decide
  trace_sub := by decide
  trace_smul := by decide
  trace_zero := by decide
  trace_dual := by decide

theorem TraceField.trace_finSum {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    {n : Nat} (f : Fin n → F) :
    tf.trace (finSum f) = finSum (fun i => tf.trace (f i)) := by
  induction n with
  | zero =>
    simp only [finSum]
    exact tf.trace_zero
  | succ n ih =>
    simp only [finSum]
    rw [tf.trace_add, ih]

/-! ## 6. Symplectic Pauli Phase Space `SympVec F n`, Bilinear Forms & Symplectic Weight -/

/-- Phase-space vector `(x | z) ∈ F^n × F^n` representing a `q`-ary Pauli operator on `n` qudits. -/
structure SympVec (F : Type) (n : Nat) where
  x : Fin n → F
  z : Fin n → F

namespace SympVec

theorem ext {F : Type} {n : Nat} {u v : SympVec F n}
    (hx : ∀ i, u.x i = v.x i) (hz : ∀ i, u.z i = v.z i) : u = v := by
  cases u; cases v
  simp only [mk.injEq]
  exact ⟨funext hx, funext hz⟩

instance instDecEq {F : Type} [QField F] {n : Nat} : DecidableEq (SympVec F n) :=
  fun u v =>
    match decForallFin n (fun i => u.x i = v.x i), decForallFin n (fun i => u.z i = v.z i) with
    | isTrue hx, isTrue hz => isTrue (ext hx hz)
    | isFalse hx, _ => isFalse (fun h => hx (fun i => by rw [h]))
    | _, isFalse hz => isFalse (fun h => hz (fun i => by rw [h]))

def zero {F : Type} [Zero F] (n : Nat) : SympVec F n :=
  ⟨fun _ => 0, fun _ => 0⟩

instance {F : Type} [Zero F] {n : Nat} : Zero (SympVec F n) := ⟨zero n⟩
instance {F : Type} [Zero F] {n : Nat} : OfNat (SympVec F n) 0 := ⟨zero n⟩

instance {F : Type} [Add F] {n : Nat} : Add (SympVec F n) where
  add u v := ⟨fun i => u.x i + v.x i, fun i => u.z i + v.z i⟩

instance {F : Type} [Neg F] {n : Nat} : Neg (SympVec F n) where
  neg u := ⟨fun i => -(u.x i), fun i => -(u.z i)⟩

instance {F : Type} [Sub F] {n : Nat} : Sub (SympVec F n) where
  sub u v := ⟨fun i => u.x i - v.x i, fun i => u.z i - v.z i⟩

/-- Scalar multiplication over the prime subfield `K`. -/
def smulK {K F : Type} [QField K] [QField F] [tf : TraceField K F] {n : Nat}
    (c : K) (u : SympVec F n) : SympVec F n :=
  ⟨fun i => tf.smulK c (u.x i), fun i => tf.smulK c (u.z i)⟩

theorem add_assoc {F : Type} [QField F] {n : Nat} (u v w : SympVec F n) :
    (u + v) + w = u + (v + w) :=
  ext (fun i => QField.add_assoc (u.x i) (v.x i) (w.x i))
      (fun i => QField.add_assoc (u.z i) (v.z i) (w.z i))

theorem add_comm {F : Type} [QField F] {n : Nat} (u v : SympVec F n) :
    u + v = v + u :=
  ext (fun i => QField.add_comm (u.x i) (v.x i))
      (fun i => QField.add_comm (u.z i) (v.z i))

theorem zero_add {F : Type} [QField F] {n : Nat} (u : SympVec F n) :
    (0 : SympVec F n) + u = u :=
  ext (fun i => QField.zero_add (u.x i))
      (fun i => QField.zero_add (u.z i))

theorem add_zero {F : Type} [QField F] {n : Nat} (u : SympVec F n) :
    u + (0 : SympVec F n) = u :=
  ext (fun i => QField.add_zero (u.x i))
      (fun i => QField.add_zero (u.z i))

theorem neg_add_cancel {F : Type} [QField F] {n : Nat} (u : SympVec F n) :
    (-u) + u = 0 :=
  ext (fun i => QField.neg_add_cancel (u.x i))
      (fun i => QField.neg_add_cancel (u.z i))

theorem add_neg_cancel {F : Type} [QField F] {n : Nat} (u : SympVec F n) :
    u + (-u) = 0 :=
  ext (fun i => QField.add_neg_cancel (u.x i))
      (fun i => QField.add_neg_cancel (u.z i))

end SympVec

/-- `F`-bilinear symplectic inner product `⟨u, v⟩_s = ∑_i (u.x_i · v.z_i - u.z_i · v.x_i) ∈ F`. -/
def sympForm {F : Type} [QField F] {n : Nat} (u v : SympVec F n) : F :=
  finSum (fun i => u.x i * v.z i - u.z i * v.x i)

/-- `K`-bilinear trace-symplectic inner product `⟨u, v⟩_ts = Tr_{F/K}(⟨u, v⟩_s) ∈ K`. -/
def traceSympForm {K F : Type} [QField K] [QField F] [tf : TraceField K F] {n : Nat}
    (u v : SympVec F n) : K :=
  tf.trace (sympForm u v)

/-- `𝔽_q`-symplectic orthogonality immediately implies trace-symplectic orthogonality. -/
theorem symp_ortho_implies_trace_symp_ortho {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    {n : Nat} (u v : SympVec F n) (h : sympForm u v = 0) :
    traceSympForm (K := K) u v = 0 := by
  unfold traceSympForm
  rw [h, tf.trace_zero]

theorem sympForm_self {F : Type} [QField F] {n : Nat} (u : SympVec F n) :
    sympForm u u = 0 := by
  unfold sympForm
  rw [finSum_congr (g := fun _ => 0)]
  · exact finSum_zero n
  · intro i
    rw [QField.mul_comm (u.x i) (u.z i), QField.sub_self]

theorem traceSympForm_self {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    {n : Nat} (u : SympVec F n) :
    traceSympForm (K := K) u u = 0 :=
  symp_ortho_implies_trace_symp_ortho u u (sympForm_self u)

theorem sympForm_skew {F : Type} [QField F] {n : Nat} (u v : SympVec F n) :
    sympForm u v = -(sympForm v u) := by
  unfold sympForm
  rw [← finSum_neg]
  apply finSum_congr
  intro i
  rw [QField.sub_eq_add_neg, QField.sub_eq_add_neg, QField.neg_add, QField.neg_neg,
      QField.add_comm, QField.mul_comm (v.x i) (u.z i), QField.mul_comm (v.z i) (u.x i)]

theorem traceSympForm_skew {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    {n : Nat} (u v : SympVec F n) :
    traceSympForm (K := K) u v = -(traceSympForm (K := K) v u) := by
  unfold traceSympForm
  rw [sympForm_skew u v, tf.trace_neg]

theorem sympForm_add_left {F : Type} [QField F] {n : Nat} (u₁ u₂ v : SympVec F n) :
    sympForm (u₁ + u₂) v = sympForm u₁ v + sympForm u₂ v := by
  unfold sympForm
  rw [← finSum_add]
  apply finSum_congr
  intro i
  change (u₁.x i + u₂.x i) * v.z i - (u₁.z i + u₂.z i) * v.x i =
         (u₁.x i * v.z i - u₁.z i * v.x i) + (u₂.x i * v.z i - u₂.z i * v.x i)
  rw [QField.right_distrib, QField.right_distrib,
      QField.sub_eq_add_neg, QField.sub_eq_add_neg, QField.sub_eq_add_neg,
      QField.neg_add]
  calc (u₁.x i * v.z i + u₂.x i * v.z i) + (-(u₁.z i * v.x i) + -(u₂.z i * v.x i))
    _ = u₁.x i * v.z i + (u₂.x i * v.z i + (-(u₁.z i * v.x i) + -(u₂.z i * v.x i))) := by
      rw [QField.add_assoc]
    _ = u₁.x i * v.z i + (-(u₁.z i * v.x i) + (u₂.x i * v.z i + -(u₂.z i * v.x i))) := by
      rw [← QField.add_assoc (u₂.x i * v.z i), QField.add_comm (u₂.x i * v.z i) (-(u₁.z i * v.x i)),
          QField.add_assoc (-(u₁.z i * v.x i))]
    _ = (u₁.x i * v.z i + -(u₁.z i * v.x i)) + (u₂.x i * v.z i + -(u₂.z i * v.x i)) := by
      rw [← QField.add_assoc]

theorem sympForm_add_right {F : Type} [QField F] {n : Nat} (u v₁ v₂ : SympVec F n) :
    sympForm u (v₁ + v₂) = sympForm u v₁ + sympForm u v₂ := by
  rw [sympForm_skew u (v₁ + v₂), sympForm_add_left, QField.neg_add,
      ← sympForm_skew u v₁, ← sympForm_skew u v₂]

theorem traceSympForm_add_left {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    {n : Nat} (u₁ u₂ v : SympVec F n) :
    traceSympForm (K := K) (u₁ + u₂) v = traceSympForm (K := K) u₁ v + traceSympForm (K := K) u₂ v := by
  unfold traceSympForm
  rw [sympForm_add_left, tf.trace_add]

theorem traceSympForm_add_right {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    {n : Nat} (u v₁ v₂ : SympVec F n) :
    traceSympForm (K := K) u (v₁ + v₂) = traceSympForm (K := K) u v₁ + traceSympForm (K := K) u v₂ := by
  unfold traceSympForm
  rw [sympForm_add_right, tf.trace_add]

theorem sympForm_smulK_left {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    {n : Nat} (c : K) (u v : SympVec F n) :
    sympForm (SympVec.smulK c u) v = tf.smulK c (sympForm u v) := by
  unfold sympForm SympVec.smulK
  induction n with
  | zero =>
    simp only [finSum]
    exact (tf.smul_zero c).symm
  | succ n ih =>
    simp only [finSum]
    rw [tf.smul_add, ← ih (u := ⟨fun i => u.x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩,
                                  fun i => u.z ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩⟩)
                           (v := ⟨fun i => v.x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩,
                                  fun i => v.z ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩⟩)]
    have hterm : tf.smulK c (u.x ⟨n, Nat.lt_succ_self n⟩) * v.z ⟨n, Nat.lt_succ_self n⟩ -
                 tf.smulK c (u.z ⟨n, Nat.lt_succ_self n⟩) * v.x ⟨n, Nat.lt_succ_self n⟩ =
                 tf.smulK c (u.x ⟨n, Nat.lt_succ_self n⟩ * v.z ⟨n, Nat.lt_succ_self n⟩ -
                             u.z ⟨n, Nat.lt_succ_self n⟩ * v.x ⟨n, Nat.lt_succ_self n⟩) := by
      rw [tf.smul_mul_left, tf.smul_mul_left, QField.sub_eq_add_neg, QField.sub_eq_add_neg,
          tf.smul_add, tf.smul_neg]
    rw [hterm]

theorem traceSympForm_smulK_left {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    {n : Nat} (c : K) (u v : SympVec F n) :
    traceSympForm (K := K) (SympVec.smulK c u) v = c * traceSympForm (K := K) u v := by
  unfold traceSympForm
  rw [sympForm_smulK_left, tf.trace_smul]

theorem traceSympForm_smulK_right {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    {n : Nat} (c : K) (u v : SympVec F n) :
    traceSympForm (K := K) u (SympVec.smulK c v) = c * traceSympForm (K := K) u v := by
  rw [traceSympForm_skew u (SympVec.smulK c v), traceSympForm_smulK_left,
      ← QField.mul_neg, ← traceSympForm_skew u v]

theorem traceSympForm_zero_left {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    {n : Nat} (v : SympVec F n) :
    traceSympForm (K := K) 0 v = 0 := by
  have h : (0 : SympVec F n) = SympVec.smulK (0 : K) 0 :=
    SympVec.ext (fun _ => (tf.zero_smul 0).symm) (fun _ => (tf.zero_smul 0).symm)
  rw [h, traceSympForm_smulK_left, QField.zero_mul]

theorem traceSympForm_zero_right {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    {n : Nat} (u : SympVec F n) :
    traceSympForm (K := K) u 0 = 0 := by
  rw [traceSympForm_skew, traceSympForm_zero_left, QField.neg_zero]

/-! ### Symplectic Weight -/

/-- Single-qudit symplectic weight (`0` if `(x, z) = (0, 0)`, `1` otherwise). -/
def coordWeight {F : Type} [QField F] (x z : F) : Nat :=
  if x = 0 ∧ z = 0 then 0 else 1

/-- Exact symplectic weight `wt_s(u) = |{ i : (u.x_i, u.z_i) ≠ (0, 0) }|`. -/
def sympWeight {F : Type} [QField F] : {n : Nat} → SympVec F n → Nat
  | 0, _ => 0
  | n + 1, u =>
    sympWeight ⟨fun i : Fin n => u.x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩,
                fun i : Fin n => u.z ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩⟩ +
    coordWeight (u.x ⟨n, Nat.lt_succ_self n⟩) (u.z ⟨n, Nat.lt_succ_self n⟩)

theorem coordWeight_eq_zero_iff {F : Type} [QField F] (x z : F) :
    coordWeight x z = 0 ↔ (x = 0 ∧ z = 0) := by
  unfold coordWeight
  by_cases h : x = 0 ∧ z = 0
  · simp [h]
  · simp [h]

theorem sympWeight_eq_zero_iff {F : Type} [QField F] {n : Nat} (u : SympVec F n) :
    sympWeight u = 0 ↔ u = 0 := by
  induction n with
  | zero =>
    simp only [sympWeight, true_iff]
    exact SympVec.ext (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  | succ n ih =>
    simp only [sympWeight]
    constructor
    · intro h
      have h1 : sympWeight ⟨fun i : Fin n => u.x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩,
                            fun i : Fin n => u.z ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩⟩ = 0 := by omega
      have h2 : coordWeight (u.x ⟨n, Nat.lt_succ_self n⟩) (u.z ⟨n, Nat.lt_succ_self n⟩) = 0 := by omega
      have hu' := (ih _).mp h1
      have hlast := (coordWeight_eq_zero_iff _ _).mp h2
      apply SympVec.ext
      · intro ⟨k, hk⟩
        by_cases hkn : k = n
        · subst hkn; exact hlast.1
        · have hk' : k < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkn
          exact congrFun (congrArg SympVec.x hu') ⟨k, hk'⟩
      · intro ⟨k, hk⟩
        by_cases hkn : k = n
        · subst hkn; exact hlast.2
        · have hk' : k < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkn
          exact congrFun (congrArg SympVec.z hu') ⟨k, hk'⟩
    · intro hu
      subst hu
      have h1 : sympWeight (0 : SympVec F n) = 0 := (ih 0).mpr rfl
      have h2 : coordWeight (0 : F) (0 : F) = 0 := by simp [coordWeight]
      exact Nat.add_eq_zero_iff.mpr ⟨h1, h2⟩

theorem coordWeight_add_le {F : Type} [QField F] (x₁ z₁ x₂ z₂ : F) :
    coordWeight (x₁ + x₂) (z₁ + z₂) ≤ coordWeight x₁ z₁ + coordWeight x₂ z₂ := by
  unfold coordWeight
  by_cases h1 : x₁ = 0 ∧ z₁ = 0
  · rcases h1 with ⟨hx1, hz1⟩
    subst hx1; subst hz1
    rw [QField.zero_add, QField.zero_add]
    simp
  · by_cases h2 : x₂ = 0 ∧ z₂ = 0
    · rcases h2 with ⟨hx2, hz2⟩
      subst hx2; subst hz2
      rw [QField.add_zero, QField.add_zero]
      simp [h1]
    · simp [h1, h2]
      split <;> omega

theorem sympWeight_add_le {F : Type} [QField F] {n : Nat} (u v : SympVec F n) :
    sympWeight (u + v) ≤ sympWeight u + sympWeight v := by
  induction n with
  | zero => simp [sympWeight]
  | succ n ih =>
    let u' : SympVec F n := ⟨fun i => u.x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩,
                             fun i => u.z ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩⟩
    let v' : SympVec F n := ⟨fun i => v.x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩,
                             fun i => v.z ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩⟩
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    have hinit : sympWeight (u' + v') ≤ sympWeight u' + sympWeight v' := ih u' v'
    have hlast := coordWeight_add_le (u.x last) (u.z last) (v.x last) (v.z last)
    change sympWeight (u' + v') + coordWeight (u.x last + v.x last) (u.z last + v.z last) ≤
           (sympWeight u' + coordWeight (u.x last) (u.z last)) +
           (sympWeight v' + coordWeight (v.x last) (v.z last))
    omega

/-! ## 7. Exact Binary Pauli Weight-Parity Homomorphism & Type I / Type II Dichotomy -/

/-- Single-qubit exact weight-parity identity:
    `wt_1(a + c, b + d) ≡ wt_1(a, b) + wt_1(c, d) + (a·d - b·c) [MOD 2]`. -/
theorem binary_coord_weight_parity (x₁ z₁ x₂ z₂ : Fp 2) :
    coordWeight (x₁ + x₂) (z₁ + z₂) % 2 =
    (coordWeight x₁ z₁ + coordWeight x₂ z₂ + (x₁ * z₂ - z₁ * x₂).val) % 2 := by
  revert x₁ z₁ x₂ z₂; decide

theorem fp2_finSum_val_mod2 : {n : Nat} → (f : Fin n → Fp 2) → (g : Fin n → Nat) →
    (∀ i, (f i).val = g i % 2) →
    (finSum f).val = (finSum g) % 2
  | 0, _, _, _ => rfl
  | n + 1, f, g, hfg => by
    simp only [finSum]
    have ih := fp2_finSum_val_mod2
      (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => hfg _)
    have hlast := hfg ⟨n, Nat.lt_succ_self n⟩
    change ((finSum fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val +
            (f ⟨n, Nat.lt_succ_self n⟩).val) % 2 =
           (finSum (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
            g ⟨n, Nat.lt_succ_self n⟩) % 2
    rw [ih, hlast]
    omega

/-- **Exact Binary Pauli Weight-Parity Identity (All Pairs):**
    For all `u, v ∈ 𝔽_2^{2n}`, `wt(u + v) ≡ wt(u) + wt(v) + ⟨u, v⟩_s (mod 2)`. -/
theorem binary_weight_parity_full {n : Nat} (u v : SympVec (Fp 2) n) :
    sympWeight (u + v) % 2 = (sympWeight u + sympWeight v + (sympForm u v).val) % 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let u' : SympVec (Fp 2) n :=
      ⟨fun i => u.x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩,
       fun i => u.z ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩⟩
    let v' : SympVec (Fp 2) n :=
      ⟨fun i => v.x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩,
       fun i => v.z ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩⟩
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    have ih' := ih u' v'
    have hcoord := binary_coord_weight_parity (u.x last) (u.z last) (v.x last) (v.z last)
    have hsymp : (sympForm u v).val =
        ((sympForm u' v').val + (u.x last * v.z last - u.z last * v.x last).val) % 2 := rfl
    have hwt_uv : sympWeight (u + v) =
        sympWeight (u' + v') + coordWeight (u.x last + v.x last) (u.z last + v.z last) := rfl
    have hwt_u : sympWeight u = sympWeight u' + coordWeight (u.x last) (u.z last) := rfl
    have hwt_v : sympWeight v = sympWeight v' + coordWeight (v.x last) (v.z last) := rfl
    rw [hwt_uv, hwt_u, hwt_v, hsymp]
    omega

/-- **Binary Pauli Weight-Parity Homomorphism Theorem:**
    Whenever two binary Pauli operators `u, v ∈ 𝔽_2^{2n}` commute (`⟨u, v⟩_s = 0`),
    `wt(u + v) ≡ wt(u) + wt(v) [MOD 2]`. -/
theorem binary_weight_parity_hom {n : Nat} (u v : SympVec (Fp 2) n)
    (hcomm : sympForm u v = 0) :
    sympWeight (u + v) % 2 = (sympWeight u + sympWeight v) % 2 := by
  rw [binary_weight_parity_full u v, hcomm]
  have hz : ((0 : Fp 2)).val = 0 := rfl
  rw [hz, Nat.add_zero]

/-! ## 8. Stabilizer Code Predicates (`IsStabilizerCode`, Pure vs. Degenerate, Type I vs. Type II) -/

/-- `K`-linear combination `∑_{i : Fin r} c_i · H_i` of symplectic rows. -/
def linCombSymp {K F : Type} [QField K] [QField F] [TraceField K F] {r n : Nat}
    (c : Fin r → K) (H : Fin r → SympVec F n) : SympVec F n :=
  ⟨fun j => finSum (fun i => TraceField.smulK (c i) ((H i).x j)),
   fun j => finSum (fun i => TraceField.smulK (c i) ((H i).z j))⟩

theorem linCombSymp_zero {K F : Type} [QField K] [QField F] [tf : TraceField K F] {r n : Nat}
    (H : Fin r → SympVec F n) :
    linCombSymp (fun _ : Fin r => (0 : K)) H = 0 := by
  apply SympVec.ext <;> intro j <;> simp only [linCombSymp, SympVec.zero]
  · rw [finSum_congr (g := fun _ => 0)]
    · exact finSum_zero r
    · intro i; exact tf.zero_smul _
  · rw [finSum_congr (g := fun _ => 0)]
    · exact finSum_zero r
    · intro i; exact tf.zero_smul _

theorem linCombSymp_add {K F : Type} [QField K] [QField F] [tf : TraceField K F] {r n : Nat}
    (c₁ c₂ : Fin r → K) (H : Fin r → SympVec F n) :
    linCombSymp (fun i => c₁ i + c₂ i) H = linCombSymp c₁ H + linCombSymp c₂ H := by
  apply SympVec.ext <;> intro j
  · change finSum (fun i => tf.smulK (c₁ i + c₂ i) ((H i).x j)) =
           finSum (fun i => tf.smulK (c₁ i) ((H i).x j)) + finSum (fun i => tf.smulK (c₂ i) ((H i).x j))
    rw [← finSum_add]
    exact finSum_congr (fun i => tf.add_smul (c₁ i) (c₂ i) ((H i).x j))
  · change finSum (fun i => tf.smulK (c₁ i + c₂ i) ((H i).z j)) =
           finSum (fun i => tf.smulK (c₁ i) ((H i).z j)) + finSum (fun i => tf.smulK (c₂ i) ((H i).z j))
    rw [← finSum_add]
    exact finSum_congr (fun i => tf.add_smul (c₁ i) (c₂ i) ((H i).z j))

theorem linCombSymp_smul {K F : Type} [QField K] [QField F] [tf : TraceField K F] {r n : Nat}
    (a : K) (c : Fin r → K) (H : Fin r → SympVec F n) :
    linCombSymp (fun i => a * c i) H = SympVec.smulK a (linCombSymp c H) := by
  induction r with
  | zero =>
    apply SympVec.ext <;> intro j <;> simp [linCombSymp, SympVec.smulK, finSum, tf.smul_zero]
  | succ r ih =>
    let H' : Fin r → SympVec F n := fun i => H ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let c' : Fin r → K := fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have ih' := ih c' H'
    apply SympVec.ext <;> intro j
    · change finSum (fun i : Fin r => tf.smulK (a * c' i) ((H' i).x j)) +
             tf.smulK (a * c ⟨r, Nat.lt_succ_self r⟩) ((H ⟨r, Nat.lt_succ_self r⟩).x j) =
             tf.smulK a (finSum (fun i : Fin r => tf.smulK (c' i) ((H' i).x j)) +
                         tf.smulK (c ⟨r, Nat.lt_succ_self r⟩) ((H ⟨r, Nat.lt_succ_self r⟩).x j))
      rw [tf.smul_add, ← tf.mul_smul]
      have hx := congrFun (congrArg SympVec.x ih') j
      exact congrArg (fun t => t + _) hx
    · change finSum (fun i : Fin r => tf.smulK (a * c' i) ((H' i).z j)) +
             tf.smulK (a * c ⟨r, Nat.lt_succ_self r⟩) ((H ⟨r, Nat.lt_succ_self r⟩).z j) =
             tf.smulK a (finSum (fun i : Fin r => tf.smulK (c' i) ((H' i).z j)) +
                         tf.smulK (c ⟨r, Nat.lt_succ_self r⟩) ((H ⟨r, Nat.lt_succ_self r⟩).z j))
      rw [tf.smul_add, ← tf.mul_smul]
      have hz := congrFun (congrArg SympVec.z ih') j
      exact congrArg (fun t => t + _) hz

theorem linCombSymp_single {K F : Type} [QField K] [QField F] [tf : TraceField K F] {r n : Nat}
    (i₀ : Fin r) (H : Fin r → SympVec F n) :
    linCombSymp (fun i => if i = i₀ then (1 : K) else 0) H = H i₀ := by
  induction r with
  | zero => exact Fin.elim0 i₀
  | succ r ih =>
    let H' : Fin r → SympVec F n := fun i => H ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    by_cases hi : i₀.val = r
    · have heq : i₀ = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext hi
      subst heq
      apply SympVec.ext <;> intro j
      · change finSum (fun i : Fin r =>
            tf.smulK (if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) = ⟨r, Nat.lt_succ_self r⟩ then (1 : K) else 0)
              ((H' i).x j)) +
            tf.smulK (if (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = ⟨r, Nat.lt_succ_self r⟩ then (1 : K) else 0)
              ((H ⟨r, Nat.lt_succ_self r⟩).x j) = (H ⟨r, Nat.lt_succ_self r⟩).x j
        have hz : finSum (fun i : Fin r =>
            tf.smulK (if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) = ⟨r, Nat.lt_succ_self r⟩ then (1 : K) else 0)
              ((H' i).x j)) = 0 := by
          rw [finSum_congr (g := fun _ => 0)]
          · exact finSum_zero r
          · intro i
            have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) ≠ ⟨r, Nat.lt_succ_self r⟩ :=
              fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)
            simp [hne, tf.zero_smul]
        rw [hz, if_pos rfl, tf.one_smul, QField.zero_add]
      · change finSum (fun i : Fin r =>
            tf.smulK (if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) = ⟨r, Nat.lt_succ_self r⟩ then (1 : K) else 0)
              ((H' i).z j)) +
            tf.smulK (if (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = ⟨r, Nat.lt_succ_self r⟩ then (1 : K) else 0)
              ((H ⟨r, Nat.lt_succ_self r⟩).z j) = (H ⟨r, Nat.lt_succ_self r⟩).z j
        have hz : finSum (fun i : Fin r =>
            tf.smulK (if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) = ⟨r, Nat.lt_succ_self r⟩ then (1 : K) else 0)
              ((H' i).z j)) = 0 := by
          rw [finSum_congr (g := fun _ => 0)]
          · exact finSum_zero r
          · intro i
            have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) ≠ ⟨r, Nat.lt_succ_self r⟩ :=
              fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)
            simp [hne, tf.zero_smul]
        rw [hz, if_pos rfl, tf.one_smul, QField.zero_add]
    · let i' : Fin r := ⟨i₀.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i₀.isLt) hi⟩
      have ih' := ih i' H'
      have hne_last : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) ≠ i₀ :=
        fun h => hi (congrArg Fin.val h).symm
      apply SympVec.ext <;> intro j
      · change finSum (fun i : Fin r =>
            tf.smulK (if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) = i₀ then (1 : K) else 0)
              ((H' i).x j)) +
            tf.smulK (if (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = i₀ then (1 : K) else 0)
              ((H ⟨r, Nat.lt_succ_self r⟩).x j) = (H i₀).x j
        rw [if_neg hne_last, tf.zero_smul, QField.add_zero]
        have hcongr : finSum (fun i : Fin r =>
            tf.smulK (if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) = i₀ then (1 : K) else 0)
              ((H' i).x j)) =
            finSum (fun i : Fin r => tf.smulK (if i = i' then (1 : K) else 0) ((H' i).x j)) := by
          apply finSum_congr
          intro i
          by_cases hval : i.val = i₀.val
          · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) = i₀ := Fin.ext hval
            have h2 : i = i' := Fin.ext hval
            rw [if_pos h1, if_pos h2]
          · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) ≠ i₀ := fun h => hval (congrArg Fin.val h)
            have h2 : i ≠ i' := fun h => hval (congrArg Fin.val h)
            rw [if_neg h1, if_neg h2]
        rw [hcongr]
        have hx := congrFun (congrArg SympVec.x ih') j
        have hi0 : H' i' = H i₀ := congrArg H (Fin.ext rfl)
        rw [hi0] at hx
        exact hx
      · change finSum (fun i : Fin r =>
            tf.smulK (if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) = i₀ then (1 : K) else 0)
              ((H' i).z j)) +
            tf.smulK (if (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = i₀ then (1 : K) else 0)
              ((H ⟨r, Nat.lt_succ_self r⟩).z j) = (H i₀).z j
        rw [if_neg hne_last, tf.zero_smul, QField.add_zero]
        have hcongr : finSum (fun i : Fin r =>
            tf.smulK (if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) = i₀ then (1 : K) else 0)
              ((H' i).z j)) =
            finSum (fun i : Fin r => tf.smulK (if i = i' then (1 : K) else 0) ((H' i).z j)) := by
          apply finSum_congr
          intro i
          by_cases hval : i.val = i₀.val
          · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) = i₀ := Fin.ext hval
            have h2 : i = i' := Fin.ext hval
            rw [if_pos h1, if_pos h2]
          · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) ≠ i₀ := fun h => hval (congrArg Fin.val h)
            have h2 : i ≠ i' := fun h => hval (congrArg Fin.val h)
            rw [if_neg h1, if_neg h2]
        rw [hcongr]
        have hz := congrFun (congrArg SympVec.z ih') j
        have hi0 : H' i' = H i₀ := congrArg H (Fin.ext rfl)
        rw [hi0] at hz
        exact hz

theorem traceSympForm_linComb_left {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    {r n : Nat} (c : Fin r → K) (H : Fin r → SympVec F n) (v : SympVec F n) :
    traceSympForm (K := K) (linCombSymp c H) v =
    finSum (fun i => c i * traceSympForm (K := K) (H i) v) := by
  induction r with
  | zero =>
    have h0 : linCombSymp c H = 0 := by
      apply SympVec.ext <;> intro j <;> rfl
    rw [h0, traceSympForm_zero_left]
    rfl
  | succ r ih =>
    let H' : Fin r → SympVec F n := fun i => H ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let c' : Fin r → K := fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hsplit : linCombSymp c H =
        linCombSymp c' H' + SympVec.smulK (c ⟨r, Nat.lt_succ_self r⟩) (H ⟨r, Nat.lt_succ_self r⟩) := by
      apply SympVec.ext <;> intro j <;> rfl
    rw [hsplit, traceSympForm_add_left, ih c' H', traceSympForm_smulK_left]
    rfl

/-- `K`-linear independence of `r` stabilizer generator rows (`rank_K(H) = r`). -/
def LinearIndepSymp (K : Type) {F : Type} [QField K] [QField F] [TraceField K F]
    {r n : Nat} (H : Fin r → SympVec F n) : Prop :=
  ∀ c : Fin r → K, linCombSymp c H = 0 → ∀ i : Fin r, c i = 0

/-- Pairwise trace-symplectic self-orthogonality (`H Ω_ts H^T = 0`). -/
def IsTraceIsotropic (K : Type) {F : Type} [QField K] [QField F] [TraceField K F]
    {r n : Nat} (H : Fin r → SympVec F n) : Prop :=
  ∀ i j : Fin r, traceSympForm (K := K) (H i) (H j) = 0

/-- The `K`-linear stabilizer subspace `C = rowSpan_K(H)`. -/
def stabSubspace (K : Type) {F : Type} [QField K] [QField F] [TraceField K F]
    {r n : Nat} (H : Fin r → SympVec F n) (v : SympVec F n) : Prop :=
  ∃ c : Fin r → K, v = linCombSymp c H

/-- The trace-symplectic centralizer `C^{⊥_ts} = { v : ∀ i, ⟨H_i, v⟩_ts = 0 }`. -/
def stabDual (K : Type) {F : Type} [QField K] [QField F] [TraceField K F]
    {r n : Nat} (H : Fin r → SympVec F n) (v : SympVec F n) : Prop :=
  ∀ i : Fin r, traceSympForm (K := K) (H i) v = 0

theorem stabSubspace_subset_stabDual {K F : Type} [QField K] [QField F] [TraceField K F]
    {r n : Nat} {H : Fin r → SympVec F n} (hiso : IsTraceIsotropic K H)
    {v : SympVec F n} (hv : stabSubspace K H v) :
    stabDual K H v := by
  rcases hv with ⟨c, rfl⟩
  intro i
  rw [traceSympForm_skew (H i) (linCombSymp c H), traceSympForm_linComb_left]
  have hz : finSum (fun j => c j * traceSympForm (K := K) (H j) (H i)) = 0 := by
    rw [finSum_congr (g := fun _ => 0)]
    · exact finSum_zero r
    · intro j; rw [hiso j i, QField.mul_zero]
  rw [hz, QField.neg_zero]

theorem stabDual_ortho_subspace {K F : Type} [QField K] [QField F] [TraceField K F]
    {r n : Nat} {H : Fin r → SympVec F n} {u v : SympVec F n}
    (hu : stabSubspace K H u) (hv : stabDual K H v) :
    traceSympForm (K := K) u v = 0 := by
  rcases hu with ⟨c, rfl⟩
  rw [traceSympForm_linComb_left]
  rw [finSum_congr (g := fun _ => 0)]
  · exact finSum_zero r
  · intro i; rw [hv i, QField.mul_zero]

/-- Valid stabilizer generator matrix: full `K`-rank and trace-symplectic self-orthogonality. -/
def IsStabilizerGen (K : Type) {F : Type} [QField K] [QField F] [TraceField K F]
    {r n : Nat} (H : Fin r → SympVec F n) : Prop :=
  LinearIndepSymp K H ∧ IsTraceIsotropic K H

/-- Nontrivial detectable logical/normalizer vectors matching Markus Grassl's `codetables.de`
    and Rains (1998) convention:
    - for `k > 0`: `C^{⊥_ts} \ C` (allowing degenerate low-weight stabilizers inside `C`);
    - for `k = 0`: `C^{⊥_ts} \ {0}` (`= C \ {0}` for self-dual stabilizer states). -/
def IsNontrivialLogical (K : Type) {F : Type} [QField K] [QField F] [TraceField K F]
    {r n : Nat} (k : Nat) (H : Fin r → SympVec F n) (v : SympVec F n) : Prop :=
  if k = 0 then
    stabDual K H v ∧ v ≠ 0
  else
    stabDual K H v ∧ ¬ stabSubspace K H v

/-- **`IsStabilizerCode` Predicate (`[[n, k, ≥ d]]_q` where `q = |K|^deg = |F|`):**
    An additive stabilizer code on `n` qudits encoding `k` logical qudits (`k ≤ n`) with
    minimum distance at least `d`, specified by `m(n - k)` `K`-linearly independent,
    pairwise trace-symplectic orthogonal generator rows. -/
def IsStabilizerCode (K F : Type) [QField K] [QField F] [tf : TraceField K F]
    (n k d : Nat) (H : Fin (tf.deg * (n - k)) → SympVec F n) : Prop :=
  k ≤ n ∧
  IsStabilizerGen K H ∧
  ∀ v : SympVec F n, IsNontrivialLogical K k H v → d ≤ sympWeight v

/-- **`IsExactStabilizerCode` Predicate (`[[n, k, d]]_q` with exact minimum distance `d`):**
    Satisfies `IsStabilizerCode K F n k d H` and possesses an explicit logical witness of weight `d`. -/
def IsExactStabilizerCode (K F : Type) [QField K] [QField F] [tf : TraceField K F]
    (n k d : Nat) (H : Fin (tf.deg * (n - k)) → SympVec F n) : Prop :=
  IsStabilizerCode K F n k d H ∧
  ∃ w : SympVec F n, IsNontrivialLogical K k H w ∧ sympWeight w = d

/-- **`IsPureStabilizerCode` Predicate (pure `[[n, k, ≥ d]]_q`):**
    Every nonzero vector in `C^{⊥_ts} \ {0}` has symplectic weight at least `d`. -/
def IsPureStabilizerCode (K F : Type) [QField K] [QField F] [tf : TraceField K F]
    (n k d : Nat) (H : Fin (tf.deg * (n - k)) → SympVec F n) : Prop :=
  k ≤ n ∧
  IsStabilizerGen K H ∧
  ∀ v : SympVec F n, stabDual K H v → v ≠ 0 → d ≤ sympWeight v

theorem pure_implies_stabilizerCode {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    {n k d : Nat} {H : Fin (tf.deg * (n - k)) → SympVec F n}
    (hpure : IsPureStabilizerCode K F n k d H) :
    IsStabilizerCode K F n k d H := by
  rcases hpure with ⟨hkn, hgen, hw⟩
  refine ⟨hkn, hgen, fun v hv => ?_⟩
  unfold IsNontrivialLogical at hv
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte] at hv
    exact hw v hv.1 hv.2
  · simp only [hk, ↓reduceIte] at hv
    apply hw v hv.1
    intro hv0
    subst hv0
    exact hv.2 ⟨fun _ => 0, (linCombSymp_zero H).symm⟩

theorem selfDual_stabilizerCode_isPure {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    {n d : Nat} {H : Fin (tf.deg * (n - 0)) → SympVec F n}
    (hcode : IsStabilizerCode K F n 0 d H) :
    IsPureStabilizerCode K F n 0 d H := by
  rcases hcode with ⟨hkn, hgen, hw⟩
  refine ⟨hkn, hgen, fun v hdual hne => hw v ?_⟩
  simp [IsNontrivialLogical, hdual, hne]

/-! ### Binary Type I / Type II Stabilizer Dichotomy -/

/-- A binary stabilizer code is **Type II** (even) if every element of `C` has even symplectic weight. -/
def IsTypeIIBinary {r n : Nat} (H : Fin r → SympVec (Fp 2) n) : Prop :=
  ∀ u : SympVec (Fp 2) n, stabSubspace (Fp 2) H u → sympWeight u % 2 = 0

/-- A binary stabilizer code is **Type I** (odd) if `C` contains at least one odd-weight stabilizer. -/
def IsTypeIBinary {r n : Nat} (H : Fin r → SympVec (Fp 2) n) : Prop :=
  ∃ u : SympVec (Fp 2) n, stabSubspace (Fp 2) H u ∧ sympWeight u % 2 = 1

/-- Every binary stabilizer code is strictly Type II or Type I, and `IsTypeIIBinary H` holds
    if and only if every generator row `H i` has even symplectic weight! -/
theorem binary_typeII_iff_rows_even {r n : Nat} {H : Fin r → SympVec (Fp 2) n}
    (hiso : IsTraceIsotropic (Fp 2) H) :
    IsTypeIIBinary H ↔ ∀ i : Fin r, sympWeight (H i) % 2 = 0 := by
  constructor
  · intro hII i
    exact hII (H i) ⟨fun j => if j = i then 1 else 0, (linCombSymp_single i H).symm⟩
  · intro hrows u hu
    rcases hu with ⟨c, rfl⟩
    induction r with
    | zero =>
      have hz : linCombSymp c H = 0 := by apply SympVec.ext <;> intro j <;> rfl
      rw [hz, (sympWeight_eq_zero_iff 0).mpr rfl]
    | succ r ih =>
      let H' : Fin r → SympVec (Fp 2) n := fun i => H ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      let c' : Fin r → Fp 2 := fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      let last : Fin (r + 1) := ⟨r, Nat.lt_succ_self r⟩
      have hiso' : IsTraceIsotropic (Fp 2) H' := fun i j => hiso _ _
      have hrows' : ∀ i : Fin r, sympWeight (H' i) % 2 = 0 := fun i => hrows _
      have hsplit : linCombSymp c H =
          linCombSymp c' H' + SympVec.smulK (c last) (H last) := by
        apply SympVec.ext <;> intro j <;> rfl
      have hcomm : sympForm (linCombSymp c' H') (SympVec.smulK (c last) (H last)) = 0 := by
        change traceSympForm (K := Fp 2) (linCombSymp c' H') (SympVec.smulK (c last) (H last)) = 0
        rw [traceSympForm_smulK_right, traceSympForm_linComb_left]
        have hz : finSum (fun i : Fin r => c' i * traceSympForm (K := Fp 2) (H' i) (H last)) = 0 := by
          rw [finSum_congr (g := fun _ => 0)]
          · exact finSum_zero r
          · intro i; rw [hiso _ last, QField.mul_zero]
        rw [hz, QField.mul_zero]
      rw [hsplit, binary_weight_parity_hom _ _ hcomm]
      have h1 : sympWeight (linCombSymp c' H') % 2 = 0 := ih hiso' hrows' c'
      have h2 : sympWeight (SympVec.smulK (c last) (H last)) % 2 = 0 := by
        rcases c last with ⟨cv, hcv⟩
        match cv with
        | 0 =>
          have h0 : SympVec.smulK (⟨0, hcv⟩ : Fp 2) (H last) = 0 :=
            SympVec.ext (fun _ => QField.zero_mul _) (fun _ => QField.zero_mul _)
          rw [h0, (sympWeight_eq_zero_iff 0).mpr rfl]
        | 1 =>
          have h1s : SympVec.smulK (⟨1, hcv⟩ : Fp 2) (H last) = H last :=
            SympVec.ext (fun _ => QField.one_mul _) (fun _ => QField.one_mul _)
          rw [h1s]
          exact hrows last
        | m + 2 => omega
      omega

theorem binary_stabilizer_type_dichotomy {r n : Nat} (H : Fin r → SympVec (Fp 2) n) :
    IsTypeIIBinary H ∨ IsTypeIBinary H := by
  match decForallFin r (fun i => false) with
  | _ =>
    by_cases h : ∃ u : SympVec (Fp 2) n, stabSubspace (Fp 2) H u ∧ sympWeight u % 2 = 1
    · exact Or.inr h
    · apply Or.inl
      intro u hu
      have hmod := Nat.mod_two_eq_zero_or_one (sympWeight u)
      rcases hmod with h0 | h1
      · exact h0
      · exact False.elim (h ⟨u, hu, h1⟩)

/-! ### Explicit `K`-Coordinate Isomorphism `SympVec F n ≃ (Fin (2 * deg * n) → K)` & Fast Rank Witness -/

theorem smulK_finSum {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    {m : Nat} (a : K) (f : Fin m → F) :
    tf.smulK a (finSum f) = finSum (fun k => tf.smulK a (f k)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact tf.smul_zero a
  | succ m ih =>
    simp only [finSum]
    rw [tf.smul_add, ih]

theorem finSum_F_add {F : Type} [QField F] {m : Nat} (f g : Fin m → F) :
    finSum (fun i => f i + g i) = finSum f + finSum g :=
  finSum_add f g

theorem finSum_F_comm {F : Type} [QField F] {r m : Nat} (f : Fin r → Fin m → F) :
    finSum (fun i => finSum (fun k => f i k)) = finSum (fun k => finSum (fun i => f i k)) :=
  finSum_comm f

theorem smulK_finSum_scalars {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    {r : Nat} (c : Fin r → K) (x : F) :
    finSum (fun i => tf.smulK (c i) x) = tf.smulK (finSum c) x := by
  induction r with
  | zero =>
    simp only [finSum]
    exact (tf.zero_smul x).symm
  | succ r ih =>
    simp only [finSum]
    rw [ih, tf.add_smul]

theorem coords_linComb {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    {r : Nat} (c : Fin r → K) (g : Fin r → F) (d : Fin tf.deg) :
    tf.coords (finSum (fun i => tf.smulK (c i) (g i))) d =
    finSum (fun i => c i * tf.coords (g i) d) := by
  have h1 : finSum (fun i => tf.smulK (c i) (g i)) =
      finSum (fun k : Fin tf.deg => tf.smulK (finSum (fun i => c i * tf.coords (g i) k)) (tf.basis k)) := by
    have hterm : (fun i => tf.smulK (c i) (g i)) =
        (fun i => finSum (fun k : Fin tf.deg => tf.smulK (c i * tf.coords (g i) k) (tf.basis k))) := by
      funext i
      calc tf.smulK (c i) (g i)
        _ = tf.smulK (c i) (finSum (fun k => tf.smulK (tf.coords (g i) k) (tf.basis k))) :=
            congrArg (tf.smulK (c i)) (tf.basis_sum (g i)).symm
        _ = finSum (fun k => tf.smulK (c i) (tf.smulK (tf.coords (g i) k) (tf.basis k))) :=
            smulK_finSum (c i) _
        _ = finSum (fun k => tf.smulK (c i * tf.coords (g i) k) (tf.basis k)) :=
            finSum_congr (fun k => (tf.mul_smul (c i) (tf.coords (g i) k) (tf.basis k)).symm)
    rw [hterm, finSum_F_comm]
    exact finSum_congr (fun k => smulK_finSum_scalars (fun i => c i * tf.coords (g i) k) (tf.basis k))
  rw [h1, tf.coords_basis]

theorem coordIdx_lt {m n : Nat} (q : Fin n) (r : Nat) (hr : r < 2 * m) :
    q.val * (2 * m) + r < 2 * m * n := by
  calc q.val * (2 * m) + r
    _ < q.val * (2 * m) + 2 * m := Nat.add_lt_add_left hr _
    _ = (q.val + 1) * (2 * m) := (Nat.succ_mul q.val (2 * m)).symm
    _ ≤ n * (2 * m) := Nat.mul_le_mul_right (2 * m) q.isLt
    _ = 2 * m * n := Nat.mul_comm n (2 * m)

/-- Flatten `SympVec F n` to `(Fin (2 * deg * n) → K)`:
    index `qIdx * (2 * deg) + cIdx` stores `x`-coord `cIdx` of qudit `qIdx`,
    index `qIdx * (2 * deg) + deg + cIdx` stores `z`-coord `cIdx` of qudit `qIdx`. -/
def sympToCoords (K : Type) {F : Type} [QField K] [QField F] [tf : TraceField K F]
    {n : Nat} (u : SympVec F n) (idx : Fin (2 * tf.deg * n)) : K :=
  let qIdx := idx.val / (2 * tf.deg)
  let rem  := idx.val % (2 * tf.deg)
  have hq : qIdx < n := Nat.div_lt_of_lt_mul idx.isLt
  let cIdx := rem % tf.deg
  have hc : cIdx < tf.deg := Nat.mod_lt rem tf.deg_pos
  if rem < tf.deg then
    tf.coords (u.x ⟨qIdx, hq⟩) ⟨cIdx, hc⟩
  else
    tf.coords (u.z ⟨qIdx, hq⟩) ⟨cIdx, hc⟩

/-- Reconstruct `SympVec F n` from `(Fin (2 * deg * n) → K)`. -/
def sympOfCoords (K : Type) {F : Type} [QField K] [QField F] [tf : TraceField K F]
    {n : Nat} (v : Fin (2 * tf.deg * n) → K) : SympVec F n :=
  ⟨fun q => finSum (fun d : Fin tf.deg =>
      tf.smulK (v ⟨q.val * (2 * tf.deg) + d.val,
        coordIdx_lt q d.val (by have _ := d.isLt; omega)⟩) (tf.basis d)),
   fun q => finSum (fun d : Fin tf.deg =>
      tf.smulK (v ⟨q.val * (2 * tf.deg) + tf.deg + d.val, by
        rw [Nat.add_assoc]
        exact coordIdx_lt q (tf.deg + d.val) (by have _ := d.isLt; omega)⟩) (tf.basis d))⟩

theorem sympOfCoords_toCoords {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    {n : Nat} (u : SympVec F n) :
    sympOfCoords K (sympToCoords K u) = u := by
  have hpos2 : 0 < 2 * tf.deg := by have _ := tf.deg_pos; omega
  apply SympVec.ext <;> intro q
  · simp only [sympOfCoords]
    have hcongr : (fun d : Fin tf.deg =>
        tf.smulK (sympToCoords K u ⟨q.val * (2 * tf.deg) + d.val,
          coordIdx_lt q d.val (by have _ := d.isLt; omega)⟩) (tf.basis d)) =
        (fun d : Fin tf.deg => tf.smulK (tf.coords (u.x q) d) (tf.basis d)) := by
      funext d
      apply congrArg (fun s => tf.smulK s (tf.basis d))
      unfold sympToCoords
      have hd2 : d.val < 2 * tf.deg := by have _ := d.isLt; omega
      have hdiv : (q.val * (2 * tf.deg) + d.val) / (2 * tf.deg) = q.val := by
        rw [Nat.mul_comm q.val (2 * tf.deg), Nat.mul_add_div hpos2, Nat.div_eq_of_lt hd2, Nat.add_zero]
      have hmod : (q.val * (2 * tf.deg) + d.val) % (2 * tf.deg) = d.val := by
        rw [Nat.mul_comm q.val (2 * tf.deg), Nat.mul_add_mod, Nat.mod_eq_of_lt hd2]
      have hmod2 : d.val % tf.deg = d.val := Nat.mod_eq_of_lt d.isLt
      simp only [hdiv, hmod, d.isLt, ↓reduceIte, hmod2]
    rw [hcongr, tf.basis_sum]
  · simp only [sympOfCoords]
    have hcongr : (fun d : Fin tf.deg =>
        tf.smulK (sympToCoords K u ⟨q.val * (2 * tf.deg) + tf.deg + d.val, by
          rw [Nat.add_assoc]
          exact coordIdx_lt q (tf.deg + d.val) (by have _ := d.isLt; omega)⟩) (tf.basis d)) =
        (fun d : Fin tf.deg => tf.smulK (tf.coords (u.z q) d) (tf.basis d)) := by
      funext d
      apply congrArg (fun s => tf.smulK s (tf.basis d))
      unfold sympToCoords
      have hd2 : tf.deg + d.val < 2 * tf.deg := by have _ := d.isLt; omega
      have hassoc : q.val * (2 * tf.deg) + tf.deg + d.val = q.val * (2 * tf.deg) + (tf.deg + d.val) :=
        Nat.add_assoc _ _ _
      have hdiv : (q.val * (2 * tf.deg) + tf.deg + d.val) / (2 * tf.deg) = q.val := by
        rw [hassoc, Nat.mul_comm q.val (2 * tf.deg), Nat.mul_add_div hpos2, Nat.div_eq_of_lt hd2, Nat.add_zero]
      have hmod : (q.val * (2 * tf.deg) + tf.deg + d.val) % (2 * tf.deg) = tf.deg + d.val := by
        rw [hassoc, Nat.mul_comm q.val (2 * tf.deg), Nat.mul_add_mod, Nat.mod_eq_of_lt hd2]
      have hnotlt : ¬ (tf.deg + d.val < tf.deg) := by omega
      have hmod2 : (tf.deg + d.val) % tf.deg = d.val := by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt d.isLt]
      simp only [hdiv, hmod, hnotlt, ↓reduceIte, hmod2]
    rw [hcongr, tf.basis_sum]

theorem toCoords_sympOfCoords {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    {n : Nat} (v : Fin (2 * tf.deg * n) → K) (idx : Fin (2 * tf.deg * n)) :
    sympToCoords K (sympOfCoords K (F := F) v) idx = v idx := by
  unfold sympToCoords sympOfCoords
  dsimp only
  split
  · next hlt =>
    rw [tf.coords_basis]
    apply congrArg v
    apply Fin.ext
    dsimp only
    have hrem_lt : idx.val % (2 * tf.deg) < tf.deg := hlt
    have hc : (idx.val % (2 * tf.deg)) % tf.deg = idx.val % (2 * tf.deg) := Nat.mod_eq_of_lt hrem_lt
    rw [hc, Nat.mul_comm _ (2 * tf.deg), Nat.div_add_mod]
  · next hge =>
    rw [tf.coords_basis]
    apply congrArg v
    apply Fin.ext
    dsimp only
    have hrem_lt2 : idx.val % (2 * tf.deg) < 2 * tf.deg :=
      Nat.mod_lt idx.val (by have _ := tf.deg_pos; omega)
    have hrem_ge : tf.deg ≤ idx.val % (2 * tf.deg) := Nat.le_of_not_lt hge
    have hdiff : idx.val % (2 * tf.deg) - tf.deg < tf.deg := by omega
    have hmod_eq : (idx.val % (2 * tf.deg)) % tf.deg = idx.val % (2 * tf.deg) - tf.deg := by
      have hsplit : idx.val % (2 * tf.deg) = tf.deg + (idx.val % (2 * tf.deg) - tf.deg) := by omega
      conv => lhs; rw [hsplit]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hdiff]
    rw [hmod_eq]
    have hsum : (idx.val / (2 * tf.deg)) * (2 * tf.deg) + tf.deg + (idx.val % (2 * tf.deg) - tf.deg) =
                (2 * tf.deg) * (idx.val / (2 * tf.deg)) + idx.val % (2 * tf.deg) := by
      rw [Nat.mul_comm (idx.val / (2 * tf.deg)) (2 * tf.deg)]
      omega
    rw [hsum, Nat.div_add_mod]

theorem sympToCoords_linComb {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    {r n : Nat} (c : Fin r → K) (H : Fin r → SympVec F n) (idx : Fin (2 * tf.deg * n)) :
    sympToCoords K (linCombSymp c H) idx =
    finSum (fun i => c i * sympToCoords K (H i) idx) := by
  unfold sympToCoords linCombSymp
  dsimp only
  split
  · exact coords_linComb c _ _
  · exact coords_linComb c _ _

theorem sympToCoords_zero {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    {n : Nat} (idx : Fin (2 * tf.deg * n)) :
    sympToCoords K (0 : SympVec F n) idx = 0 := by
  have h0 : (0 : SympVec F n) = linCombSymp (fun _ : Fin 0 => (0 : K)) (fun i => Fin.elim0 i) := by
    apply SympVec.ext <;> intro j <;> rfl
  rw [h0, sympToCoords_linComb]
  rfl

/-- Fast `O(r²)` upper-triangular pivot witness for `LinearIndepSymp K H`:
    given pivot columns `pivots : Fin r → Fin (2 * deg * n)`, verifies that `H i` is
    nonzero at `pivots i` and zero at `pivots j` for all `j < i` (which holds automatically for RREF!). -/
def HasUpperTriPivots (K : Type) {F : Type} [QField K] [QField F] [tf : TraceField K F]
    {r n : Nat} (H : Fin r → SympVec F n) (pivots : Fin r → Fin (2 * tf.deg * n)) : Prop :=
  (∀ i : Fin r, sympToCoords K (H i) (pivots i) ≠ 0) ∧
  (∀ i j : Fin r, j.val < i.val → sympToCoords K (H i) (pivots j) = 0)

theorem linearIndep_of_upperTriPivots {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    {r n : Nat} (H : Fin r → SympVec F n) (pivots : Fin r → Fin (2 * tf.deg * n))
    (hpiv : HasUpperTriPivots K H pivots) :
    LinearIndepSymp K H := by
  intro c hc
  have hstrong : ∀ m : Nat, (hm : m < r) → c ⟨m, hm⟩ = 0 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      let idx_m : Fin r := ⟨m, hm⟩
      have hcol : sympToCoords K (linCombSymp c H) (pivots idx_m) = 0 := by
        rw [hc, sympToCoords_zero]
      rw [sympToCoords_linComb] at hcol
      have hcongr : finSum (fun i : Fin r => c i * sympToCoords K (H i) (pivots idx_m)) =
          finSum (fun i : Fin r => if i = idx_m then c idx_m * sympToCoords K (H idx_m) (pivots idx_m) else 0) := by
        apply finSum_congr
        intro i
        by_cases heq : i = idx_m
        · subst heq; simp
        · simp only [heq, ↓reduceIte]
          have hne_val : i.val ≠ m := fun h => heq (Fin.ext h)
          by_cases hlt : i.val < m
          · rw [ih i.val hlt i.isLt, QField.zero_mul]
          · have hgt : m < i.val := by omega
            rw [hpiv.2 i idx_m hgt, QField.mul_zero]
      rw [hcongr, finSum_single] at hcol
      rcases QField.mul_eq_zero hcol with hc0 | hp0
      · exact hc0
      · exact False.elim (hpiv.1 idx_m hp0)
  intro i
  exact hstrong i.val i.isLt

end QecCert


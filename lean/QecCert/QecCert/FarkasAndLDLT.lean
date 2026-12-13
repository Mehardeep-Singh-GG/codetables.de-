/-
  QecCert/FarkasAndLDLT.lean
  Self-contained formalization over exact rationals `ℚ` (`QRat`) and Gaussian integers `ℤ[i]`:
    1. `QRat` (`ℚ`): Quotient-based exact rational ordered field (`QField QRat`, decidable `=`, `≤`, `<`).
    2. `farkas_infeasible`: Exact rational LP / Split-LP Farkas dual infeasibility soundness theorem
       (handling equality `"eq"` and inequality `"ge"` rows with `A_0 = 1, A_j ≥ 0` for `j ≥ 1`,
       plus inhomogeneous corollary and exact integer Krawtchouk polynomial constructor).
    3. `ldlt_psd` & `sdp_dual_infeasible`: Exact rational `Y = L D L^T` (`D_k ≥ 0`) positive
       semidefiniteness soundness (`∀ v, 0 ≤ v^T Y v`), Gram-matrix trace nonnegativity
       (`0 ≤ Tr((B^T B) Y)`), and block-diagonal SDP dual infeasibility refutation theorem.
    4. `cws_knill_laflamme`: Formal proof over the `2^n`-dimensional Gaussian-integer Hilbert space
       `((Fin n → Fp 2) → GaussInt)` that the binary Cayley-graph independent-set + degenerate
       hyperplane criterion on `(Γ, C)` implies exact Knill-Laflamme error-detection conditions
       `⟨ψ_a | i^s X^u Z^v | ψ_b⟩ = λ_P δ_{a,b}` for all `n`-qubit Pauli errors of weight `< d`.

  Zero external dependencies, zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/

import QecCert.Symplectic
import QecCert.Propagation

namespace QecCert

/-! ## 1. Exact Rational Field `QRat` (`ℚ`) and Ordered Ring Lemmas -/

/-- Unreduced fraction `num / den` with `den > 0`. -/
structure PreRat where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace PreRat

theorem denInt_pos (a : PreRat) : (0 : Int) < (a.den : Int) := by
  have h := a.den_pos
  omega

theorem denInt_nonneg (a : PreRat) : (0 : Int) ≤ (a.den : Int) := by
  have h := a.den_pos
  omega

theorem denInt_ne_zero (a : PreRat) : (a.den : Int) ≠ 0 := by
  have h := a.den_pos
  omega

def Rel (a b : PreRat) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem rel_refl (a : PreRat) : Rel a a := rfl

theorem rel_symm {a b : PreRat} (h : Rel a b) : Rel b a := h.symm

theorem rel_trans {a b c : PreRat} (hab : Rel a b) (hbc : Rel b c) : Rel a c := by
  unfold Rel at *
  have h1 : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
      _ = (a.num * (b.den : Int)) * (c.den : Int) := Int.mul_right_comm _ _ _
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := Int.mul_right_comm _ _ _
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = (c.num * (a.den : Int)) * (b.den : Int) := Int.mul_right_comm _ _ _
  exact Int.eq_of_mul_eq_mul_right (denInt_ne_zero b) h1

instance setoid : Setoid PreRat where
  r := Rel
  iseqv := ⟨rel_refl, rel_symm, rel_trans⟩

theorem nat_div_pos {a b : Nat} (hle : b ≤ a) (hb : 0 < b) : 0 < a / b := by
  by_cases h0 : a / b = 0
  · have hmod : a % b < b := Nat.mod_lt a hb
    have hdiv := Nat.div_add_mod a b
    rw [h0, Nat.mul_zero, Nat.zero_add] at hdiv
    omega
  · exact Nat.pos_of_ne_zero h0

/-- GCD-reduced rational addition (keeps denominators compact during kernel `decide` evaluation). -/
def add (a b : PreRat) : PreRat :=
  let rawNum : Int := a.num * (b.den : Int) + b.num * (a.den : Int)
  let rawDen : Nat := a.den * b.den
  have hraw : 0 < rawDen := Nat.mul_pos a.den_pos b.den_pos
  let g : Nat := Nat.gcd rawNum.natAbs rawDen
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right rawNum.natAbs hraw
  have hg_dvd_den : g ∣ rawDen := Nat.gcd_dvd_right rawNum.natAbs rawDen
  have hden_pos : 0 < rawDen / g := nat_div_pos (Nat.le_of_dvd hraw hg_dvd_den) hg_pos
  ⟨rawNum / (g : Int), rawDen / g, hden_pos⟩

theorem int_ediv_mul_of_dvd (n : Int) (g : Nat) (hdvd : g ∣ n.natAbs) :
    (n / (g : Int)) * (g : Int) = n := by
  have hdvd_int : (g : Int) ∣ n := Int.ofNat_dvd_left.mpr hdvd
  rcases hdvd_int with ⟨k, rfl⟩
  by_cases hg : g = 0
  · subst hg; simp
  · have hg_ne : (g : Int) ≠ 0 := by omega
    rw [Int.mul_comm (g : Int) k, Int.mul_ediv_cancel k hg_ne]

theorem add_rel_raw (a b : PreRat) :
    Rel (add a b) ⟨a.num * (b.den : Int) + b.num * (a.den : Int),
                   a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩ := by
  unfold Rel add
  dsimp only
  let rawNum : Int := a.num * (b.den : Int) + b.num * (a.den : Int)
  let rawDen : Nat := a.den * b.den
  let g : Nat := Nat.gcd rawNum.natAbs rawDen
  have hdvd_num : g ∣ rawNum.natAbs := Nat.gcd_dvd_left rawNum.natAbs rawDen
  have hdvd_den : g ∣ rawDen := Nat.gcd_dvd_right rawNum.natAbs rawDen
  have hden_eq : ((rawDen / g : Nat) : Int) * (g : Int) = (rawDen : Int) := by
    have hnat : (rawDen / g) * g = rawDen := Nat.div_mul_cancel hdvd_den
    exact_mod_cast hnat
  calc (rawNum / (g : Int)) * (rawDen : Int)
    _ = (rawNum / (g : Int)) * (((rawDen / g : Nat) : Int) * (g : Int)) := by rw [hden_eq]
    _ = ((rawNum / (g : Int)) * (g : Int)) * ((rawDen / g : Nat) : Int) := by
        rw [← Int.mul_assoc, Int.mul_right_comm]
    _ = rawNum * ((rawDen / g : Nat) : Int) := by rw [int_ediv_mul_of_dvd rawNum g hdvd_num]

def neg (a : PreRat) : PreRat :=
  ⟨-a.num, a.den, a.den_pos⟩

def mul (a b : PreRat) : PreRat :=
  let rawNum : Int := a.num * b.num
  let rawDen : Nat := a.den * b.den
  have hraw : 0 < rawDen := Nat.mul_pos a.den_pos b.den_pos
  let g : Nat := Nat.gcd rawNum.natAbs rawDen
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right rawNum.natAbs hraw
  have hg_dvd_den : g ∣ rawDen := Nat.gcd_dvd_right rawNum.natAbs rawDen
  have hden_pos : 0 < rawDen / g := nat_div_pos (Nat.le_of_dvd hraw hg_dvd_den) hg_pos
  ⟨rawNum / (g : Int), rawDen / g, hden_pos⟩

theorem mul_rel_raw (a b : PreRat) :
    Rel (mul a b) ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩ := by
  unfold Rel mul
  dsimp only
  let rawNum : Int := a.num * b.num
  let rawDen : Nat := a.den * b.den
  let g : Nat := Nat.gcd rawNum.natAbs rawDen
  have hdvd_num : g ∣ rawNum.natAbs := Nat.gcd_dvd_left rawNum.natAbs rawDen
  have hdvd_den : g ∣ rawDen := Nat.gcd_dvd_right rawNum.natAbs rawDen
  have hden_eq : ((rawDen / g : Nat) : Int) * (g : Int) = (rawDen : Int) := by
    have hnat : (rawDen / g) * g = rawDen := Nat.div_mul_cancel hdvd_den
    exact_mod_cast hnat
  calc (rawNum / (g : Int)) * (rawDen : Int)
    _ = (rawNum / (g : Int)) * (((rawDen / g : Nat) : Int) * (g : Int)) := by rw [hden_eq]
    _ = ((rawNum / (g : Int)) * (g : Int)) * ((rawDen / g : Nat) : Int) := by
        rw [← Int.mul_assoc, Int.mul_right_comm]
    _ = rawNum * ((rawDen / g : Nat) : Int) := by rw [int_ediv_mul_of_dvd rawNum g hdvd_num]

def inv (a : PreRat) : PreRat :=
  if h : 0 < a.num then
    ⟨(a.den : Int), a.num.natAbs, by omega⟩
  else if h2 : a.num < 0 then
    ⟨-(a.den : Int), a.num.natAbs, by omega⟩
  else
    ⟨0, 1, Nat.zero_lt_one⟩

def le (a b : PreRat) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def lt (a b : PreRat) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

theorem add_congr {a₁ a₂ b₁ b₂ : PreRat} (ha : Rel a₁ a₂) (hb : Rel b₁ b₂) :
    Rel (add a₁ b₁) (add a₂ b₂) := by
  apply rel_trans (add_rel_raw a₁ b₁)
  apply rel_symm
  apply rel_trans (add_rel_raw a₂ b₂)
  apply rel_symm
  unfold Rel at *
  dsimp only
  have hd1 : ((a₁.den * b₁.den : Nat) : Int) = (a₁.den : Int) * (b₁.den : Int) := Int.ofNat_mul _ _
  have hd2 : ((a₂.den * b₂.den : Nat) : Int) = (a₂.den : Int) * (b₂.den : Int) := Int.ofNat_mul _ _
  rw [hd1, hd2, Int.add_mul, Int.add_mul]
  have hp1 : (a₁.num * (b₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int)) =
             (a₂.num * (b₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) := by
    calc (a₁.num * (b₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int))
      _ = (a₁.num * (a₂.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by
          rw [← Int.mul_assoc, Int.mul_right_comm a₁.num (b₁.den : Int) (a₂.den : Int), Int.mul_assoc]
      _ = (a₂.num * (a₁.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by rw [ha]
      _ = (a₂.num * (b₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) := by
          rw [Int.mul_comm (b₁.den : Int) (b₂.den : Int), ← Int.mul_assoc,
              Int.mul_right_comm a₂.num (a₁.den : Int) (b₂.den : Int), Int.mul_assoc]
  have hp2 : (b₁.num * (a₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int)) =
             (b₂.num * (a₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) := by
    calc (b₁.num * (a₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int))
      _ = (b₁.num * (b₂.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by
          rw [Int.mul_comm (a₂.den : Int) (b₂.den : Int), ← Int.mul_assoc,
              Int.mul_right_comm b₁.num (a₁.den : Int) (b₂.den : Int), Int.mul_assoc]
      _ = (b₂.num * (b₁.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by rw [hb]
      _ = (b₂.num * (a₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) := by
          rw [Int.mul_comm (a₁.den : Int) (a₂.den : Int), ← Int.mul_assoc,
              Int.mul_right_comm b₂.num (b₁.den : Int) (a₂.den : Int), Int.mul_assoc,
              Int.mul_comm (b₁.den : Int) (a₁.den : Int)]
  rw [hp1, hp2]

theorem neg_congr {a₁ a₂ : PreRat} (ha : Rel a₁ a₂) : Rel (neg a₁) (neg a₂) := by
  unfold Rel neg at *
  dsimp only
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem mul_congr {a₁ a₂ b₁ b₂ : PreRat} (ha : Rel a₁ a₂) (hb : Rel b₁ b₂) :
    Rel (mul a₁ b₁) (mul a₂ b₂) := by
  apply rel_trans (mul_rel_raw a₁ b₁)
  apply rel_symm
  apply rel_trans (mul_rel_raw a₂ b₂)
  apply rel_symm
  unfold Rel at *
  dsimp only
  rw [Int.ofNat_mul, Int.ofNat_mul]
  calc (a₁.num * b₁.num) * ((a₂.den : Int) * (b₂.den : Int))
    _ = (a₁.num * (a₂.den : Int)) * (b₁.num * (b₂.den : Int)) := by
        rw [← Int.mul_assoc, Int.mul_right_comm a₁.num b₁.num (a₂.den : Int), Int.mul_assoc]
    _ = (a₂.num * (a₁.den : Int)) * (b₂.num * (b₁.den : Int)) := by rw [ha, hb]
    _ = (a₂.num * b₂.num) * ((a₁.den : Int) * (b₁.den : Int)) := by
        rw [← Int.mul_assoc, Int.mul_right_comm a₂.num (a₁.den : Int) b₂.num, Int.mul_assoc]

theorem inv_congr {a₁ a₂ : PreRat} (ha : Rel a₁ a₂) : Rel (inv a₁) (inv a₂) := by
  unfold Rel inv at *
  have hd1 := denInt_pos a₁
  have hd2 := denInt_pos a₂
  by_cases h1 : 0 < a₁.num
  · have h2 : 0 < a₂.num := by
      have hpos : 0 < a₁.num * (a₂.den : Int) := Int.mul_pos h1 hd2
      rw [ha] at hpos
      by_cases hle : a₂.num ≤ 0
      · have hnp : a₂.num * (a₁.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
        omega
      · omega
    simp only [h1, h2, ↓reduceDIte]
    have ha1_abs : (a₁.num.natAbs : Int) = a₁.num := Int.natAbs_of_nonneg (by omega)
    have ha2_abs : (a₂.num.natAbs : Int) = a₂.num := Int.natAbs_of_nonneg (by omega)
    rw [ha1_abs, ha2_abs, Int.mul_comm (a₁.den : Int) a₂.num, ← ha, Int.mul_comm]
  · by_cases h1n : a₁.num < 0
    · have h2n : a₂.num < 0 := by
        have hneg : a₁.num * (a₂.den : Int) < 0 := Int.mul_neg_of_neg_of_pos h1n hd2
        rw [ha] at hneg
        by_cases hge : 0 ≤ a₂.num
        · have hnn : 0 ≤ a₂.num * (a₁.den : Int) := Int.mul_nonneg hge (by omega)
          omega
        · omega
      have h2np : ¬ (0 < a₂.num) := by omega
      simp only [h1, h1n, h2np, h2n, ↓reduceDIte]
      have ha1_abs : (a₁.num.natAbs : Int) = -a₁.num := by omega
      have ha2_abs : (a₂.num.natAbs : Int) = -a₂.num := by omega
      rw [ha1_abs, ha2_abs, Int.neg_mul, Int.mul_neg, Int.neg_neg,
          Int.neg_mul, Int.mul_neg, Int.neg_neg,
          Int.mul_comm (a₁.den : Int) a₂.num, ← ha, Int.mul_comm]
    · have h10 : a₁.num = 0 := by omega
      have h20 : a₂.num = 0 := by
        rw [h10, Int.zero_mul] at ha
        rcases Int.mul_eq_zero.mp ha.symm with hz | hd
        · exact hz
        · omega
      have h2p : ¬ (0 < a₂.num) := by omega
      have h2n : ¬ (a₂.num < 0) := by omega
      simp [h1, h1n, h2p, h2n]

theorem le_imp {a₁ a₂ b₁ b₂ : PreRat} (ha : Rel a₁ a₂) (hb : Rel b₁ b₂) (h : le a₁ b₁) :
    le a₂ b₂ := by
  unfold le Rel at *
  have hpos : (0 : Int) < (a₁.den : Int) * (b₁.den : Int) :=
    Int.mul_pos (denInt_pos a₁) (denInt_pos b₁)
  apply Int.le_of_mul_le_mul_right _ hpos
  have h1 : (a₂.num * (b₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) =
            (a₁.num * (b₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int)) := by
    calc (a₂.num * (b₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int))
      _ = (a₂.num * (a₁.den : Int)) * ((b₂.den : Int) * (b₁.den : Int)) := by
          rw [← Int.mul_assoc, Int.mul_right_comm a₂.num (b₂.den : Int) (a₁.den : Int), Int.mul_assoc]
      _ = (a₁.num * (a₂.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by
          rw [← ha, Int.mul_comm (b₂.den : Int) (b₁.den : Int)]
      _ = (a₁.num * (b₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int)) := by
          rw [← Int.mul_assoc, Int.mul_right_comm a₁.num (a₂.den : Int) (b₁.den : Int), Int.mul_assoc]
  have h2 : (b₂.num * (a₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) =
            (b₁.num * (a₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int)) := by
    calc (b₂.num * (a₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int))
      _ = (b₂.num * (b₁.den : Int)) * ((a₂.den : Int) * (a₁.den : Int)) := by
          rw [Int.mul_comm (a₁.den : Int) (b₁.den : Int), ← Int.mul_assoc,
              Int.mul_right_comm b₂.num (a₂.den : Int) (b₁.den : Int), Int.mul_assoc]
      _ = (b₁.num * (b₂.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by
          rw [← hb, Int.mul_comm (a₂.den : Int) (a₁.den : Int)]
      _ = (b₁.num * (a₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int)) := by
          rw [← Int.mul_assoc,
              Int.mul_right_comm b₁.num (b₂.den : Int) (a₁.den : Int),
              Int.mul_right_comm (b₁.num * (a₁.den : Int)) (b₂.den : Int) (a₂.den : Int),
              Int.mul_assoc]
  rw [h1, h2]
  exact Int.mul_le_mul_of_nonneg_right h (Int.mul_nonneg (denInt_nonneg a₂) (denInt_nonneg b₂))

theorem le_congr {a₁ a₂ b₁ b₂ : PreRat} (ha : Rel a₁ a₂) (hb : Rel b₁ b₂) :
    le a₁ b₁ = le a₂ b₂ :=
  propext ⟨le_imp ha hb, le_imp (rel_symm ha) (rel_symm hb)⟩

theorem lt_congr {a₁ a₂ b₁ b₂ : PreRat} (ha : Rel a₁ a₂) (hb : Rel b₁ b₂) :
    lt a₁ b₁ = lt a₂ b₂ := by
  have hlt_eq : ∀ x y : PreRat, lt x y ↔ ¬ le y x := by
    intro x y; unfold lt le; omega
  exact propext (by rw [hlt_eq, hlt_eq, le_congr hb ha])

end PreRat

/-- Exact rational numbers `ℚ = PreRat / ≈`. -/
abbrev QRat := Quotient PreRat.setoid
notation "ℚ" => QRat

namespace QRat

def mk (num : Int) (den : Nat) (h : 0 < den := by decide) : QRat :=
  Quotient.mk PreRat.setoid ⟨num, den, h⟩

def ofInt (z : Int) : QRat :=
  Quotient.mk PreRat.setoid ⟨z, 1, Nat.zero_lt_one⟩

instance : Zero QRat := ⟨ofInt 0⟩
instance : QOne QRat := ⟨ofInt 1⟩
instance (n : Nat) : OfNat QRat n := ⟨ofInt (Int.ofNat n)⟩

instance instDecEq : DecidableEq QRat := fun q₁ q₂ =>
  Quotient.recOnSubsingleton₂ q₁ q₂ fun a b =>
    if h : a.num * (b.den : Int) = b.num * (a.den : Int) then
      isTrue (Quotient.sound h)
    else
      isFalse (fun heq => h (Quotient.exact heq))

instance : Add QRat where
  add := Quotient.lift₂ (fun a b => Quotient.mk PreRat.setoid (PreRat.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (PreRat.add_congr ha hb))

instance : Neg QRat where
  neg := Quotient.lift (fun a => Quotient.mk PreRat.setoid (PreRat.neg a))
    (fun _ _ ha => Quotient.sound (PreRat.neg_congr ha))

instance : Sub QRat where
  sub a b := a + (-b)

instance : Mul QRat where
  mul := Quotient.lift₂ (fun a b => Quotient.mk PreRat.setoid (PreRat.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (PreRat.mul_congr ha hb))

instance : QInv QRat where
  inv := Quotient.lift (fun a => Quotient.mk PreRat.setoid (PreRat.inv a))
    (fun _ _ ha => Quotient.sound (PreRat.inv_congr ha))

instance : LE QRat where
  le := Quotient.lift₂ PreRat.le (fun _ _ _ _ ha hb => PreRat.le_congr ha hb)

instance : LT QRat where
  lt := Quotient.lift₂ PreRat.lt (fun _ _ _ _ ha hb => PreRat.lt_congr ha hb)

instance instDecLE (q₁ q₂ : QRat) : Decidable (q₁ ≤ q₂) :=
  Quotient.recOnSubsingleton₂ q₁ q₂ fun a b =>
    inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

instance instDecLT (q₁ q₂ : QRat) : Decidable (q₁ < q₂) :=
  Quotient.recOnSubsingleton₂ q₁ q₂ fun a b =>
    inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

private def rawAdd (a b : PreRat) : PreRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

private def rawMul (a b : PreRat) : PreRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

private theorem add_mk_eq_raw (a b : PreRat) :
    (Quotient.mk PreRat.setoid a + Quotient.mk PreRat.setoid b : QRat) =
    Quotient.mk PreRat.setoid (rawAdd a b) :=
  Quotient.sound (PreRat.add_rel_raw a b)

private theorem mul_mk_eq_raw (a b : PreRat) :
    (Quotient.mk PreRat.setoid a * Quotient.mk PreRat.setoid b : QRat) =
    Quotient.mk PreRat.setoid (rawMul a b) :=
  Quotient.sound (PreRat.mul_rel_raw a b)

instance instQField : QField QRat where
  decEq := instDecEq
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c fun x y z => ?_
    rw [add_mk_eq_raw, add_mk_eq_raw, add_mk_eq_raw, add_mk_eq_raw]
    apply Quotient.sound
    show PreRat.Rel _ _
    unfold PreRat.Rel rawAdd
    dsimp only
    simp only [Int.ofNat_mul, Int.add_mul, Int.add_assoc]
    have t1 : ((x.num * (y.den : Int)) * (z.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) =
              (x.num * ((y.den : Int) * (z.den : Int))) * (((x.den : Int) * (y.den : Int)) * (z.den : Int)) := by
      rw [Int.mul_assoc x.num (y.den : Int) (z.den : Int), Int.mul_assoc (x.den : Int) (y.den : Int) (z.den : Int)]
    have t2 : ((y.num * (x.den : Int)) * (z.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) =
              ((y.num * (z.den : Int)) * (x.den : Int)) * (((x.den : Int) * (y.den : Int)) * (z.den : Int)) := by
      rw [Int.mul_right_comm y.num (x.den : Int) (z.den : Int), Int.mul_assoc (x.den : Int) (y.den : Int) (z.den : Int)]
    have t3 : (z.num * ((x.den : Int) * (y.den : Int))) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) =
              ((z.num * (y.den : Int)) * (x.den : Int)) * (((x.den : Int) * (y.den : Int)) * (z.den : Int)) := by
      rw [← Int.mul_assoc (x.den : Int) (y.den : Int) (z.den : Int),
          Int.mul_comm (x.den : Int) (y.den : Int),
          ← Int.mul_assoc z.num (y.den : Int) (x.den : Int),
          Int.mul_comm (y.den : Int) (x.den : Int)]
    rw [t1, t2, t3]
  add_comm a b := by
    refine Quotient.inductionOn₂ a b fun x y => ?_
    rw [add_mk_eq_raw, add_mk_eq_raw]
    apply Quotient.sound
    show PreRat.Rel _ _
    unfold PreRat.Rel rawAdd
    dsimp only
    rw [Int.ofNat_mul, Int.ofNat_mul, Int.add_comm (x.num * (y.den : Int)), Int.mul_comm (x.den : Int) (y.den : Int)]
  zero_add a := by
    refine Quotient.inductionOn a fun x => ?_
    change Quotient.mk PreRat.setoid ⟨0, 1, Nat.zero_lt_one⟩ + Quotient.mk PreRat.setoid x = _
    rw [add_mk_eq_raw]
    apply Quotient.sound
    show PreRat.Rel _ _
    unfold PreRat.Rel rawAdd
    dsimp only
    simp
  add_zero a := by
    refine Quotient.inductionOn a fun x => ?_
    change Quotient.mk PreRat.setoid x + Quotient.mk PreRat.setoid ⟨0, 1, Nat.zero_lt_one⟩ = _
    rw [add_mk_eq_raw]
    apply Quotient.sound
    show PreRat.Rel _ _
    unfold PreRat.Rel rawAdd
    dsimp only
    simp
  neg_add_cancel a := by
    refine Quotient.inductionOn a fun x => ?_
    change Quotient.mk PreRat.setoid (PreRat.neg x) + Quotient.mk PreRat.setoid x =
           Quotient.mk PreRat.setoid ⟨0, 1, Nat.zero_lt_one⟩
    rw [add_mk_eq_raw]
    apply Quotient.sound
    show PreRat.Rel _ _
    unfold PreRat.Rel rawAdd PreRat.neg
    dsimp only
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  sub_eq_add_neg _ _ := rfl
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c fun x y z => ?_
    rw [mul_mk_eq_raw, mul_mk_eq_raw, mul_mk_eq_raw, mul_mk_eq_raw]
    apply Quotient.sound
    show PreRat.Rel _ _
    unfold PreRat.Rel rawMul
    dsimp only
    rw [Int.ofNat_mul, Int.ofNat_mul, Int.ofNat_mul, Int.ofNat_mul, Int.mul_assoc x.num, Int.mul_assoc (x.den : Int)]
  mul_comm a b := by
    refine Quotient.inductionOn₂ a b fun x y => ?_
    rw [mul_mk_eq_raw, mul_mk_eq_raw]
    apply Quotient.sound
    show PreRat.Rel _ _
    unfold PreRat.Rel rawMul
    dsimp only
    rw [Int.ofNat_mul, Int.ofNat_mul, Int.mul_comm x.num, Int.mul_comm (x.den : Int)]
  one_mul a := by
    refine Quotient.inductionOn a fun x => ?_
    change Quotient.mk PreRat.setoid ⟨1, 1, Nat.zero_lt_one⟩ * Quotient.mk PreRat.setoid x = _
    rw [mul_mk_eq_raw]
    apply Quotient.sound
    show PreRat.Rel _ _
    unfold PreRat.Rel rawMul
    dsimp only
    simp
  mul_one a := by
    refine Quotient.inductionOn a fun x => ?_
    change Quotient.mk PreRat.setoid x * Quotient.mk PreRat.setoid ⟨1, 1, Nat.zero_lt_one⟩ = _
    rw [mul_mk_eq_raw]
    apply Quotient.sound
    show PreRat.Rel _ _
    unfold PreRat.Rel rawMul
    dsimp only
    simp
  left_distrib a b c := by
    refine Quotient.inductionOn₃ a b c fun x y z => ?_
    rw [add_mk_eq_raw, mul_mk_eq_raw, mul_mk_eq_raw, mul_mk_eq_raw, add_mk_eq_raw]
    apply Quotient.sound
    show PreRat.Rel _ _
    unfold PreRat.Rel rawAdd rawMul
    dsimp only
    rw [Int.ofNat_mul, Int.ofNat_mul, Int.ofNat_mul, Int.ofNat_mul, Int.ofNat_mul,
        Int.mul_add, Int.add_mul, Int.add_mul]
    apply congrArg₂ HAdd.hAdd
    · calc (x.num * (y.num * (z.den : Int))) * (((x.den : Int) * (y.den : Int)) * ((x.den : Int) * (z.den : Int)))
        _ = (x.num * y.num) * ((z.den : Int) * (((x.den : Int) * (y.den : Int)) * ((x.den : Int) * (z.den : Int)))) := by
            rw [← Int.mul_assoc x.num y.num, Int.mul_assoc (x.num * y.num)]
        _ = (x.num * y.num) * (((x.den : Int) * (z.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int)))) := by
            apply congrArg (fun t => (x.num * y.num) * t)
            rw [Int.mul_comm ((x.den : Int) * (y.den : Int)) ((x.den : Int) * (z.den : Int)),
                ← Int.mul_assoc (z.den : Int), Int.mul_comm (z.den : Int) ((x.den : Int) * (z.den : Int)),
                Int.mul_assoc ((x.den : Int) * (z.den : Int)),
                Int.mul_left_comm (z.den : Int) (x.den : Int) (y.den : Int),
                Int.mul_comm (z.den : Int) (y.den : Int)]
        _ = ((x.num * y.num) * ((x.den : Int) * (z.den : Int))) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
            rw [← Int.mul_assoc]
    · calc (x.num * (z.num * (y.den : Int))) * (((x.den : Int) * (y.den : Int)) * ((x.den : Int) * (z.den : Int)))
        _ = (x.num * z.num) * ((y.den : Int) * (((x.den : Int) * (y.den : Int)) * ((x.den : Int) * (z.den : Int)))) := by
            rw [← Int.mul_assoc x.num z.num, Int.mul_assoc (x.num * z.num)]
        _ = (x.num * z.num) * (((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int)))) := by
            apply congrArg (fun t => (x.num * z.num) * t)
            rw [← Int.mul_assoc (y.den : Int), Int.mul_comm (y.den : Int) ((x.den : Int) * (y.den : Int)),
                Int.mul_assoc ((x.den : Int) * (y.den : Int)),
                Int.mul_left_comm (y.den : Int) (x.den : Int) (z.den : Int)]
        _ = ((x.num * z.num) * ((x.den : Int) * (y.den : Int))) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
            rw [← Int.mul_assoc]
  right_distrib a b c := by
    refine Quotient.inductionOn₃ a b c fun x y z => ?_
    rw [add_mk_eq_raw, mul_mk_eq_raw, mul_mk_eq_raw, mul_mk_eq_raw, add_mk_eq_raw]
    apply Quotient.sound
    show PreRat.Rel _ _
    unfold PreRat.Rel rawAdd rawMul
    dsimp only
    rw [Int.ofNat_mul, Int.ofNat_mul, Int.ofNat_mul, Int.ofNat_mul, Int.ofNat_mul,
        Int.add_mul, Int.add_mul, Int.add_mul]
    apply congrArg₂ HAdd.hAdd
    · calc ((x.num * (y.den : Int)) * z.num) * (((x.den : Int) * (z.den : Int)) * ((y.den : Int) * (z.den : Int)))
        _ = (x.num * z.num) * ((y.den : Int) * (((x.den : Int) * (z.den : Int)) * ((y.den : Int) * (z.den : Int)))) := by
            rw [Int.mul_right_comm x.num (y.den : Int) z.num, Int.mul_assoc (x.num * z.num)]
        _ = (x.num * z.num) * (((y.den : Int) * (z.den : Int)) * (((x.den : Int) * (y.den : Int)) * (z.den : Int))) := by
            apply congrArg (fun t => (x.num * z.num) * t)
            rw [Int.mul_comm ((x.den : Int) * (z.den : Int)) ((y.den : Int) * (z.den : Int)),
                ← Int.mul_assoc (y.den : Int), Int.mul_comm (y.den : Int) ((y.den : Int) * (z.den : Int)),
                Int.mul_assoc ((y.den : Int) * (z.den : Int)),
                ← Int.mul_assoc (y.den : Int) (x.den : Int), Int.mul_comm (y.den : Int) (x.den : Int)]
        _ = ((x.num * z.num) * ((y.den : Int) * (z.den : Int))) * (((x.den : Int) * (y.den : Int)) * (z.den : Int)) := by
            rw [← Int.mul_assoc]
    · calc ((y.num * (x.den : Int)) * z.num) * (((x.den : Int) * (z.den : Int)) * ((y.den : Int) * (z.den : Int)))
        _ = (y.num * z.num) * ((x.den : Int) * (((x.den : Int) * (z.den : Int)) * ((y.den : Int) * (z.den : Int)))) := by
            rw [Int.mul_right_comm y.num (x.den : Int) z.num, Int.mul_assoc (y.num * z.num)]
        _ = (y.num * z.num) * (((x.den : Int) * (z.den : Int)) * (((x.den : Int) * (y.den : Int)) * (z.den : Int))) := by
            apply congrArg (fun t => (y.num * z.num) * t)
            rw [← Int.mul_assoc (x.den : Int) ((x.den : Int) * (z.den : Int)),
                Int.mul_comm (x.den : Int) ((x.den : Int) * (z.den : Int)),
                Int.mul_assoc ((x.den : Int) * (z.den : Int)),
                ← Int.mul_assoc (x.den : Int) (y.den : Int) (z.den : Int)]
        _ = ((y.num * z.num) * ((x.den : Int) * (z.den : Int))) * (((x.den : Int) * (y.den : Int)) * (z.den : Int)) := by
            rw [← Int.mul_assoc]
  zero_ne_one := by decide
  mul_inv_cancel a ha := by
    refine Quotient.inductionOn a (fun x ha => ?_) ha
    change Quotient.mk PreRat.setoid x * Quotient.mk PreRat.setoid (PreRat.inv x) =
           Quotient.mk PreRat.setoid ⟨1, 1, Nat.zero_lt_one⟩
    rw [mul_mk_eq_raw]
    apply Quotient.sound
    show PreRat.Rel _ _
    unfold PreRat.Rel rawMul PreRat.inv
    have hx_ne : x.num ≠ 0 := by
      intro hx0
      apply ha
      apply Quotient.sound
      show PreRat.Rel _ _
      unfold PreRat.Rel
      dsimp only
      rw [hx0, Int.zero_mul, Int.zero_mul]
    have h1_int : ((1 : Nat) : Int) = 1 := rfl
    by_cases hpos : 0 < x.num
    · simp only [hpos, ↓reduceDIte]
      have habs : (x.num.natAbs : Int) = x.num := Int.natAbs_of_nonneg (by omega)
      rw [h1_int, Int.ofNat_mul, habs, Int.mul_one, Int.one_mul, Int.mul_comm]
    · have hneg : x.num < 0 := by omega
      simp only [hpos, hneg, ↓reduceDIte]
      have habs : (x.num.natAbs : Int) = -x.num := by omega
      rw [h1_int, Int.ofNat_mul, habs, Int.mul_neg, Int.mul_neg, Int.mul_one, Int.one_mul, Int.mul_comm]
  inv_zero := by decide

theorem le_refl (a : QRat) : a ≤ a :=
  Quotient.inductionOn a fun _ => Int.le_refl _

theorem le_trans {a b c : QRat} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  refine Quotient.inductionOn₃ a b c (fun x y z hxy hyz => ?_) hab hbc
  change PreRat.le x z
  unfold PreRat.le at *
  have hy_pos : (0 : Int) < (y.den : Int) := PreRat.denInt_pos y
  apply Int.le_of_mul_le_mul_right _ hy_pos
  have h1 : (x.num * (z.den : Int)) * (y.den : Int) ≤ (y.num * (x.den : Int)) * (z.den : Int) := by
    rw [Int.mul_right_comm x.num (z.den : Int) (y.den : Int)]
    exact Int.mul_le_mul_of_nonneg_right hxy (PreRat.denInt_nonneg z)
  have h2 : (y.num * (x.den : Int)) * (z.den : Int) ≤ (z.num * (x.den : Int)) * (y.den : Int) := by
    rw [Int.mul_right_comm y.num (x.den : Int) (z.den : Int),
        Int.mul_right_comm z.num (x.den : Int) (y.den : Int)]
    exact Int.mul_le_mul_of_nonneg_right hyz (PreRat.denInt_nonneg x)
  exact Int.le_trans h1 h2

theorem lt_iff_le_not_le (a b : QRat) : a < b ↔ (a ≤ b ∧ ¬ (b ≤ a)) := by
  refine Quotient.inductionOn₂ a b fun x y => ?_
  change PreRat.lt x y ↔ (PreRat.le x y ∧ ¬ PreRat.le y x)
  unfold PreRat.lt PreRat.le
  omega

theorem not_lt_of_le {a b : QRat} (h : b ≤ a) : ¬ (a < b) := by
  intro hlt
  exact ((lt_iff_le_not_le a b).mp hlt).2 h

theorem lt_of_lt_of_le {a b c : QRat} (hab : a < b) (hbc : b ≤ c) : a < c := by
  rw [lt_iff_le_not_le] at hab ⊢
  refine ⟨le_trans hab.1 hbc, fun hca => hab.2 (le_trans hbc hca)⟩

theorem lt_of_le_of_lt {a b c : QRat} (hab : a ≤ b) (hbc : b < c) : a < c := by
  rw [lt_iff_le_not_le] at hbc ⊢
  refine ⟨le_trans hab hbc.1, fun hca => hbc.2 (le_trans hca hab)⟩

theorem add_le_add {a b c d : QRat} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  have add_le_left : ∀ (u v w : QRat), u ≤ v → u + w ≤ v + w := by
    intro u v w huv
    refine Quotient.inductionOn₃ u v w (fun x y z hxy => ?_) huv
    rw [add_mk_eq_raw, add_mk_eq_raw]
    change PreRat.le (rawAdd x z) (rawAdd y z)
    unfold PreRat.le rawAdd
    dsimp only
    rw [Int.ofNat_mul, Int.ofNat_mul, Int.add_mul, Int.add_mul]
    have h1 : (x.num * (z.den : Int)) * ((y.den : Int) * (z.den : Int)) ≤
              (y.num * (x.den : Int)) * ((z.den : Int) * (z.den : Int)) := by
      have h1a : (x.num * (z.den : Int)) * ((y.den : Int) * (z.den : Int)) =
                 (x.num * (y.den : Int)) * ((z.den : Int) * (z.den : Int)) := by
        rw [← Int.mul_assoc, Int.mul_right_comm x.num (z.den : Int) (y.den : Int), Int.mul_assoc]
      rw [h1a]
      exact Int.mul_le_mul_of_nonneg_right hxy (Int.mul_nonneg (PreRat.denInt_nonneg z) (PreRat.denInt_nonneg z))
    have h1b : (y.num * (x.den : Int)) * ((z.den : Int) * (z.den : Int)) =
               (y.num * (z.den : Int)) * ((x.den : Int) * (z.den : Int)) := by
      rw [← Int.mul_assoc, Int.mul_right_comm y.num (x.den : Int) (z.den : Int), Int.mul_assoc]
    rw [h1b] at h1
    have h2 : (z.num * (x.den : Int)) * ((y.den : Int) * (z.den : Int)) =
              (z.num * (y.den : Int)) * ((x.den : Int) * (z.den : Int)) := by
      rw [← Int.mul_assoc, Int.mul_right_comm z.num (x.den : Int) (y.den : Int), Int.mul_assoc]
    rw [h2]
    exact Int.add_le_add_right h1 _
  have s1 : a + c ≤ b + c := add_le_left a b c hab
  have s2 : b + c ≤ b + d := by
    rw [QField.add_comm b c, QField.add_comm b d]
    exact add_le_left c d b hcd
  exact le_trans s1 s2

theorem add_lt_add_of_lt_of_le {a b c d : QRat} (hab : a < b) (hcd : c ≤ d) : a + c < b + d := by
  rw [lt_iff_le_not_le] at hab ⊢
  refine ⟨add_le_add hab.1 hcd, fun hge => hab.2 ?_⟩
  have h1 : (b + d) + (-c) ≤ (a + c) + (-c) := add_le_add hge (le_refl (-c))
  rw [QField.add_assoc a c (-c), QField.add_neg_cancel, QField.add_zero] at h1
  have h2 : b + 0 ≤ b + (d + (-c)) := by
    have hd : (0 : QRat) ≤ d + (-c) := by
      have hcd' := add_le_add hcd (le_refl (-c))
      rw [QField.add_neg_cancel] at hcd'
      exact hcd'
    exact add_le_add (le_refl b) hd
  rw [QField.add_zero, ← QField.add_assoc b d (-c)] at h2
  exact le_trans h2 h1

theorem mul_nonneg {a b : QRat} (ha : (0 : QRat) ≤ a) (hb : (0 : QRat) ≤ b) : (0 : QRat) ≤ a * b := by
  refine Quotient.inductionOn₂ a b (fun x y hx hy => ?_) ha hb
  rw [mul_mk_eq_raw]
  change PreRat.le ⟨0, 1, Nat.zero_lt_one⟩ (rawMul x y)
  change PreRat.le ⟨0, 1, Nat.zero_lt_one⟩ x at hx
  change PreRat.le ⟨0, 1, Nat.zero_lt_one⟩ y at hy
  unfold PreRat.le rawMul at *
  dsimp only at *
  have hxn : 0 ≤ x.num := by omega
  have hyn : 0 ≤ y.num := by omega
  have hp : 0 ≤ x.num * y.num := Int.mul_nonneg hxn hyn
  omega

theorem mul_nonpos_of_nonpos_of_nonneg {a b : QRat} (ha : a ≤ 0) (hb : (0 : QRat) ≤ b) : a * b ≤ 0 := by
  have hna : (0 : QRat) ≤ -a := by
    have h := add_le_add ha (le_refl (-a))
    rw [QField.add_neg_cancel, QField.zero_add] at h
    exact h
  have hprod : (0 : QRat) ≤ (-a) * b := mul_nonneg hna hb
  have h1 := add_le_add hprod (le_refl (a * b))
  rw [QField.zero_add, QField.neg_mul, QField.neg_add_cancel] at h1
  exact h1

theorem sq_nonneg (a : QRat) : (0 : QRat) ≤ a * a := by
  refine Quotient.inductionOn a fun x => ?_
  rw [mul_mk_eq_raw]
  change PreRat.le ⟨0, 1, Nat.zero_lt_one⟩ (rawMul x x)
  unfold PreRat.le rawMul
  dsimp only
  by_cases h : 0 ≤ x.num
  · have hp : 0 ≤ x.num * x.num := Int.mul_nonneg h h
    omega
  · have hn : 0 ≤ (-x.num) * (-x.num) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hn
    omega

theorem finSum_nonneg : {m : Nat} → (f : Fin m → QRat) → (∀ i, (0 : QRat) ≤ f i) →
    (0 : QRat) ≤ finSum f
  | 0, _, _ => le_refl 0
  | m + 1, f, hf => by
    simp only [finSum]
    have h0 : (0 : QRat) = 0 + 0 := (QField.add_zero 0).symm
    rw [h0]
    exact add_le_add (finSum_nonneg _ (fun i => hf _)) (hf _)

theorem finSum_nonpos : {m : Nat} → (f : Fin m → QRat) → (∀ i, f i ≤ 0) →
    finSum f ≤ 0
  | 0, _, _ => le_refl 0
  | m + 1, f, hf => by
    simp only [finSum]
    have h0 : (0 : QRat) = 0 + 0 := (QField.add_zero 0).symm
    rw [h0]
    exact add_le_add (finSum_nonpos _ (fun i => hf _)) (hf _)

/-! ### Public cast lemmas (`ofInt`, `mk`) used by the reflection bridges in `QecCert/Reflection/*` -/

theorem ofInt_zero : ofInt 0 = (0 : QRat) := rfl

theorem ofInt_add (a b : Int) : ofInt (a + b) = ofInt a + ofInt b := by
  show Quotient.mk PreRat.setoid _ = Quotient.mk PreRat.setoid _ + Quotient.mk PreRat.setoid _
  rw [add_mk_eq_raw]
  apply Quotient.sound
  show PreRat.Rel _ _
  unfold PreRat.Rel rawAdd
  simp

theorem ofInt_mul (a b : Int) : ofInt (a * b) = ofInt a * ofInt b := by
  show Quotient.mk PreRat.setoid _ = Quotient.mk PreRat.setoid _ * Quotient.mk PreRat.setoid _
  rw [mul_mk_eq_raw]
  apply Quotient.sound
  show PreRat.Rel _ _
  unfold PreRat.Rel rawMul
  simp

theorem ofInt_nonneg {a : Int} (h : 0 ≤ a) : (0 : QRat) ≤ ofInt a := by
  show PreRat.le ⟨0, 1, Nat.zero_lt_one⟩ ⟨a, 1, Nat.zero_lt_one⟩
  unfold PreRat.le
  simp only [Int.ofNat_one, Int.mul_one]
  exact h

theorem ofInt_nonpos {a : Int} (h : a ≤ 0) : ofInt a ≤ (0 : QRat) := by
  show PreRat.le ⟨a, 1, Nat.zero_lt_one⟩ ⟨0, 1, Nat.zero_lt_one⟩
  unfold PreRat.le
  simp only [Int.ofNat_one, Int.mul_one]
  exact h

theorem ofInt_neg_lt {a : Int} (h : a < 0) : ofInt a < (0 : QRat) := by
  show PreRat.lt ⟨a, 1, Nat.zero_lt_one⟩ ⟨0, 1, Nat.zero_lt_one⟩
  unfold PreRat.lt
  simp only [Int.ofNat_one, Int.mul_one]
  exact h

theorem mk_zero (d : Nat) (hd : 0 < d) : mk 0 d hd = (0 : QRat) := by
  apply Quotient.sound
  show PreRat.Rel _ _
  unfold PreRat.Rel
  simp

theorem mk_add_same (a b : Int) (d : Nat) (hd : 0 < d) :
    mk a d hd + mk b d hd = mk (a + b) d hd := by
  show Quotient.mk PreRat.setoid _ + Quotient.mk PreRat.setoid _ = Quotient.mk PreRat.setoid _
  rw [add_mk_eq_raw]
  apply Quotient.sound
  show PreRat.Rel _ _
  unfold PreRat.Rel rawAdd
  dsimp only
  rw [Int.ofNat_mul, Int.add_mul, Int.add_mul, Int.mul_assoc a, Int.mul_assoc b]

theorem mk_mul (a b : Int) (d₁ d₂ : Nat) (h₁ : 0 < d₁) (h₂ : 0 < d₂) :
    mk a d₁ h₁ * mk b d₂ h₂ = mk (a * b) (d₁ * d₂) (Nat.mul_pos h₁ h₂) := by
  show Quotient.mk PreRat.setoid _ * Quotient.mk PreRat.setoid _ = Quotient.mk PreRat.setoid _
  rw [mul_mk_eq_raw]
  rfl

theorem mk_nonneg {a : Int} {d : Nat} (hd : 0 < d) (h : 0 ≤ a) : (0 : QRat) ≤ mk a d hd := by
  show PreRat.le ⟨0, 1, Nat.zero_lt_one⟩ ⟨a, d, hd⟩
  unfold PreRat.le
  simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul]
  exact h

theorem mk_congr_num {a b : Int} {d : Nat} (hd : 0 < d) (h : a = b) : mk a d hd = mk b d hd := by
  subst h; rfl

end QRat

/-! ## 2. Exact Rational LP / Split-LP Farkas Dual Soundness (`farkas_infeasible`) -/

/-- Row constraint kind in a linear / split-enumerator system (`"eq"` vs `"ge"`). -/
inductive RowKind where
  | eq : RowKind
  | ge : RowKind
  deriving DecidableEq, Repr

/-- Satisfaction of row `r` by `A : Fin (N + 1) → ℚ`:
    `∑_j M_{r, j} A_j = 0` for `.eq` rows, and `∑_j M_{r, j} A_j ≥ 0` for `.ge` rows. -/
def SatisfiesFarkasRow {N : Nat} (kind : RowKind) (row : Fin (N + 1) → ℚ) (A : Fin (N + 1) → ℚ) : Prop :=
  match kind with
  | .eq => finSum (fun j => row j * A j) = 0
  | .ge => (0 : ℚ) ≤ finSum (fun j => row j * A j)

/-- **`farkas_infeasible` (Exact Rational LP / Split-LP Farkas Soundness Theorem):**
    Given an `R × (N + 1)` rational system `(kinds, M)` and a dual multiplier vector `u : Fin R → ℚ`:
      1. `∀ r, kinds r = .ge → 0 ≤ u r`,
      2. `∑_r u r * M r 0 < 0` (strictly negative constant column combination),
      3. `∀ j : Fin N, ∑_r u r * M r (j + 1) ≤ 0` (nonpositive active variable combinations),
    no vector `A : Fin (N + 1) → ℚ` with `A 0 = 1` and `∀ j : Fin N, 0 ≤ A (j + 1)` can satisfy
    all `R` constraints! -/
theorem farkas_infeasible {R N : Nat}
    (kinds : Fin R → RowKind)
    (M : Fin R → Fin (N + 1) → ℚ)
    (u : Fin R → ℚ)
    (hu_ge : ∀ r : Fin R, kinds r = .ge → (0 : ℚ) ≤ u r)
    (hs0 : finSum (fun r : Fin R => u r * M r ⟨0, Nat.zero_lt_succ N⟩) < 0)
    (hsi : ∀ j : Fin N, finSum (fun r : Fin R => u r * M r ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) ≤ 0) :
    ¬ ∃ A : Fin (N + 1) → ℚ,
      A ⟨0, Nat.zero_lt_succ N⟩ = 1 ∧
      (∀ j : Fin N, (0 : ℚ) ≤ A ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) ∧
      (∀ r : Fin R, SatisfiesFarkasRow (kinds r) (M r) A) := by
  rintro ⟨A, hA0, hAnonneg, hrows⟩
  let S : ℚ := finSum (fun r : Fin R => u r * finSum (fun j : Fin (N + 1) => M r j * A j))
  -- 1. Row-wise evaluation gives `0 ≤ S`
  have hS_nonneg : (0 : ℚ) ≤ S := by
    apply QRat.finSum_nonneg
    intro r
    have hr := hrows r
    cases hkr : kinds r with
    | eq =>
      rw [hkr] at hr
      dsimp only [SatisfiesFarkasRow] at hr
      rw [hr, QField.mul_zero]
      exact QRat.le_refl 0
    | ge =>
      rw [hkr] at hr
      dsimp only [SatisfiesFarkasRow] at hr
      exact QRat.mul_nonneg (hu_ge r hkr) hr
  -- 2. Column-wise swap (`finSum_comm`) gives `S < 0`!
  have hS_swap : S = finSum (fun j : Fin (N + 1) => (finSum (fun r : Fin R => u r * M r j)) * A j) := by
    unfold S
    have h1 : (fun r : Fin R => u r * finSum (fun j : Fin (N + 1) => M r j * A j)) =
        (fun r : Fin R => finSum (fun j : Fin (N + 1) => (u r * M r j) * A j)) := by
      funext r
      rw [← finSum_mul_left]
      exact finSum_congr (fun j => (QField.mul_assoc (u r) (M r j) (A j)).symm)
    rw [h1, finSum_comm]
    exact finSum_congr (fun j => finSum_mul_right (fun r : Fin R => u r * M r j) (A j))
  let p0 : Fin (N + 1) := ⟨0, Nat.zero_lt_succ N⟩
  have hskip0 : ∀ t : Fin N, skipFin p0 t = ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ := by
    intro t
    apply Fin.ext
    unfold skipFin
    have hnot : ¬ (t.val < 0) := by omega
    simp [p0, hnot]
  have hS_split : S =
      (finSum (fun r : Fin R => u r * M r p0)) * A p0 +
      finSum (fun j : Fin N =>
        (finSum (fun r : Fin R => u r * M r ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) *
        A ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
    rw [hS_swap, finSum_extract_at p0]
    apply congrArg₂ HAdd.hAdd rfl
    apply finSum_congr
    intro j
    rw [hskip0 j]
  have hS_neg : S < 0 := by
    rw [hS_split, hA0, QField.mul_one]
    have htail_le : finSum (fun j : Fin N =>
        (finSum (fun r : Fin R => u r * M r ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) *
        A ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) ≤ 0 := by
      apply QRat.finSum_nonpos
      intro j
      exact QRat.mul_nonpos_of_nonpos_of_nonneg (hsi j) (hAnonneg j)
    have hlt := QRat.add_lt_add_of_lt_of_le hs0 htail_le
    rw [QField.add_zero] at hlt
    exact hlt
  exact QRat.not_lt_of_le hS_nonneg hS_neg

/-! ### Exact Integer Binomial & `Q`-ary Krawtchouk Polynomial Constructor (for `Audit.lean`) -/

/-- Exact Pascal binomial coefficient `binom n k`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def intPow (base : Int) : Nat → Int
  | 0 => 1
  | e + 1 => base * intPow base e

/-- Exact integer `Q`-ary Krawtchouk polynomial:
    `K_j^{(Q)}(i; n) = ∑_{r=0}^j (-1)^r (Q - 1)^{j - r} C(i, r) C(n - i, j - r)`. -/
def krawtchoukInt (Q n j i : Nat) : Int :=
  let rec loop : Nat → Int
    | 0 => intPow ((Q : Int) - 1) j * (binom (n - i) j : Int)
    | r + 1 =>
      let sign : Int := if (r + 1) % 2 == 0 then 1 else -1
      let term : Int :=
        if r + 1 ≤ i && j - (r + 1) ≤ n - i then
          sign * intPow ((Q : Int) - 1) (j - (r + 1)) *
          (binom i (r + 1) : Int) * (binom (n - i) (j - (r + 1)) : Int)
        else 0
      loop r + term
  if j == 0 then 1 else loop j

/-! ## 3. Exact Rational `LDL^T` Positive Semidefiniteness & SDP Dual Soundness (`ldlt_psd`) -/

/-- Quadratic form `v^T Y v = ∑_i ∑_j v_i Y_{i, j} v_j` over `ℚ`. -/
def quadForm {m : Nat} (Y : Fin m → Fin m → ℚ) (v : Fin m → ℚ) : ℚ :=
  finSum (fun i : Fin m => finSum (fun j : Fin m => v i * Y i j * v j))

/-- **`ldlt_psd` (Exact Rational `LDL^T` Positive Semidefiniteness Theorem):**
    If `Y = L · diag(D) · L^T` identically over `ℚ` with `∀ k, 0 ≤ D k`, then
    `Y` is positive semidefinite: `∀ v : Fin m → ℚ, 0 ≤ quadForm Y v` (explicitly equal
    to the weighted sum of squares `∑_k D_k (∑_i L_{i, k} v_i)² ≥ 0`). -/
theorem ldlt_psd_identity {m : Nat} (Y L : Fin m → Fin m → ℚ) (D : Fin m → ℚ)
    (hY : ∀ i j : Fin m, Y i j = finSum (fun k : Fin m => L i k * D k * L j k))
    (v : Fin m → ℚ) :
    quadForm Y v =
    finSum (fun k : Fin m => D k * (finSum (fun i : Fin m => L i k * v i) *
                                    finSum (fun j : Fin m => L j k * v j))) := by
  unfold quadForm
  have h1 : (fun i : Fin m => finSum (fun j : Fin m => v i * Y i j * v j)) =
      (fun i : Fin m => finSum (fun k : Fin m =>
        (L i k * v i) * (D k * finSum (fun j : Fin m => L j k * v j)))) := by
    funext i
    have h2 : (fun j : Fin m => v i * Y i j * v j) =
        (fun j : Fin m => finSum (fun k : Fin m =>
          (L i k * v i) * (D k * (L j k * v j)))) := by
      funext j
      rw [hY i j, ← finSum_mul_left, ← finSum_mul_right]
      apply finSum_congr
      intro k
      calc (v i * ((L i k * D k) * L j k)) * v j
        _ = v i * (((L i k * D k) * L j k) * v j) := QField.mul_assoc _ _ _
        _ = v i * ((L i k * D k) * (L j k * v j)) := by rw [QField.mul_assoc (L i k * D k) (L j k) (v j)]
        _ = (v i * (L i k * D k)) * (L j k * v j) := (QField.mul_assoc _ _ _).symm
        _ = ((v i * L i k) * D k) * (L j k * v j) := by rw [← QField.mul_assoc (v i) (L i k) (D k)]
        _ = ((L i k * v i) * D k) * (L j k * v j) := by rw [QField.mul_comm (v i) (L i k)]
        _ = (L i k * v i) * (D k * (L j k * v j)) := QField.mul_assoc _ _ _
    rw [h2, finSum_comm]
    apply finSum_congr
    intro k
    rw [← finSum_mul_left, ← finSum_mul_left]
  rw [h1, finSum_comm]
  apply finSum_congr
  intro k
  rw [finSum_mul_right, ← QField.mul_assoc, QField.mul_comm (finSum _) (D k), QField.mul_assoc]

theorem ldlt_psd {m : Nat} (Y L : Fin m → Fin m → ℚ) (D : Fin m → ℚ)
    (hY : ∀ i j : Fin m, Y i j = finSum (fun k : Fin m => L i k * D k * L j k))
    (hD : ∀ k : Fin m, (0 : ℚ) ≤ D k) :
    ∀ v : Fin m → ℚ, (0 : ℚ) ≤ quadForm Y v := by
  intro v
  rw [ldlt_psd_identity Y L D hY v]
  apply QRat.finSum_nonneg
  intro k
  exact QRat.mul_nonneg (hD k) (QRat.sq_nonneg _)

/-- Trace inner product `⟨B^T B, Y⟩ = ∑_{r : Fin p} quadForm Y (B r) ≥ 0` between any primal
    Gram PSD block `X = B^T B` and an `LDL^T`-certified dual block `Y`. -/
def gramInner {p m : Nat} (B : Fin p → Fin m → ℚ) (Y : Fin m → Fin m → ℚ) : ℚ :=
  finSum (fun i : Fin m => finSum (fun j : Fin m =>
    (finSum (fun r : Fin p => B r i * B r j)) * Y i j))

theorem ldlt_gram_inner_nonneg {p m : Nat} (B : Fin p → Fin m → ℚ)
    (Y L : Fin m → Fin m → ℚ) (D : Fin m → ℚ)
    (hY : ∀ i j : Fin m, Y i j = finSum (fun k : Fin m => L i k * D k * L j k))
    (hD : ∀ k : Fin m, (0 : ℚ) ≤ D k) :
    (0 : ℚ) ≤ gramInner B Y := by
  have hsum : gramInner B Y = finSum (fun r : Fin p => quadForm Y (B r)) := by
    unfold gramInner quadForm
    have h1 : (fun i : Fin m => finSum (fun j : Fin m =>
        (finSum (fun r : Fin p => B r i * B r j)) * Y i j)) =
        (fun i : Fin m => finSum (fun r : Fin p =>
          finSum (fun j : Fin m => B r i * Y i j * B r j))) := by
      funext i
      have h2 : (fun j : Fin m => (finSum (fun r : Fin p => B r i * B r j)) * Y i j) =
          (fun j : Fin m => finSum (fun r : Fin p => B r i * Y i j * B r j)) := by
        funext j
        rw [← finSum_mul_right]
        apply finSum_congr
        intro r
        rw [QField.mul_assoc (B r i) (B r j) (Y i j), QField.mul_comm (B r j) (Y i j),
            ← QField.mul_assoc]
      rw [h2, finSum_comm]
    rw [h1, finSum_comm]
  rw [hsum]
  apply QRat.finSum_nonneg
  intro r
  exact ldlt_psd Y L D hY hD (B r)

/-- **Block-Diagonal SDP Dual Infeasibility Soundness Theorem (`sdp_dual_infeasible`):**
    If every dual block `Y_b = L_b D_b L_b^T` (`D_b ≥ 0`) is exact rational `LDL^T`-certified,
    then no primal vector `x : Fin (N + 1) → ℚ` (`x_0 = 1`, `x_{j+1} ≥ 0`) and primal Gram
    realizations `X_b = B_b^T B_b` with `∑_b ⟨X_b, Y_b⟩ = ∑_j c_j x_j` can exist when
    `c_0 < 0` and `∀ j ≥ 1, c_j ≤ 0`! -/
theorem sdp_dual_infeasible {numBlocks N : Nat}
    (m : Fin numBlocks → Nat)
    (Y L : (b : Fin numBlocks) → Fin (m b) → Fin (m b) → ℚ)
    (D : (b : Fin numBlocks) → Fin (m b) → ℚ)
    (c : Fin (N + 1) → ℚ)
    (hY : ∀ (b : Fin numBlocks) (i j : Fin (m b)),
      Y b i j = finSum (fun k : Fin (m b) => L b i k * D b k * L b j k))
    (hD : ∀ (b : Fin numBlocks) (k : Fin (m b)), (0 : ℚ) ≤ D b k)
    (hc0 : c ⟨0, Nat.zero_lt_succ N⟩ < 0)
    (hci : ∀ j : Fin N, c ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ ≤ 0) :
    ¬ ∃ (x : Fin (N + 1) → ℚ)
        (rk : Fin numBlocks → Nat)
        (B : (b : Fin numBlocks) → Fin (rk b) → Fin (m b) → ℚ),
      x ⟨0, Nat.zero_lt_succ N⟩ = 1 ∧
      (∀ j : Fin N, (0 : ℚ) ≤ x ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) ∧
      finSum (fun b : Fin numBlocks => gramInner (B b) (Y b)) =
      finSum (fun j : Fin (N + 1) => c j * x j) := by
  rintro ⟨x, rk, B, hx0, hx_nonneg, hdual_eq⟩
  have hlhs : (0 : ℚ) ≤ finSum (fun b : Fin numBlocks => gramInner (B b) (Y b)) := by
    apply QRat.finSum_nonneg
    intro b
    exact ldlt_gram_inner_nonneg (B b) (Y b) (L b) (D b) (hY b) (hD b)
  let p0 : Fin (N + 1) := ⟨0, Nat.zero_lt_succ N⟩
  have hskip0 : ∀ t : Fin N, skipFin p0 t = ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ := by
    intro t; apply Fin.ext; unfold skipFin
    have hnot : ¬ (t.val < 0) := by omega
    simp [p0, hnot]
  have hrhs_split : finSum (fun j : Fin (N + 1) => c j * x j) =
      c p0 * x p0 + finSum (fun j : Fin N =>
        c ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ * x ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
    rw [finSum_extract_at p0]
    apply congrArg₂ HAdd.hAdd rfl
    exact finSum_congr (fun j => by rw [hskip0 j])
  have hrhs_neg : finSum (fun j : Fin (N + 1) => c j * x j) < 0 := by
    rw [hrhs_split, hx0, QField.mul_one]
    have htail : finSum (fun j : Fin N =>
        c ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ * x ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) ≤ 0 := by
      apply QRat.finSum_nonpos
      intro j
      exact QRat.mul_nonpos_of_nonpos_of_nonneg (hci j) (hx_nonneg j)
    have hlt := QRat.add_lt_add_of_lt_of_le hc0 htail
    rw [QField.add_zero] at hlt
    exact hlt
  rw [hdual_eq] at hlhs
  exact QRat.not_lt_of_le hlhs hrhs_neg

/-! ## 4. Exact Quantum-Mechanical Proof of CWS Knill–Laflamme (`cws_knill_laflamme`) -/

/-- Exact Gaussian integers `ℤ[i]` (`re + i·im`) for exact `n`-qubit Pauli/graph-state amplitudes. -/
structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GaussInt

instance : Zero GaussInt := ⟨⟨0, 0⟩⟩
instance : OfNat GaussInt 0 := ⟨⟨0, 0⟩⟩
instance : OfNat GaussInt 1 := ⟨⟨1, 0⟩⟩

instance : Add GaussInt where
  add a b := ⟨a.re + b.re, a.im + b.im⟩

instance : Mul GaussInt where
  mul a b := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

def conj (a : GaussInt) : GaussInt := ⟨a.re, -a.im⟩

def ofInt (z : Int) : GaussInt := ⟨z, 0⟩

/-- Exact powers of `i` (`s ∈ Fin 4 ↦ {1, i, -1, -i}`). -/
def iPow : Fin 4 → GaussInt
  | ⟨0, _⟩ => ⟨1, 0⟩
  | ⟨1, _⟩ => ⟨0, 1⟩
  | ⟨2, _⟩ => ⟨-1, 0⟩
  | ⟨3, _⟩ => ⟨0, -1⟩

theorem add_comm (a b : GaussInt) : a + b = b + a := by
  cases a; cases b
  show GaussInt.mk _ _ = GaussInt.mk _ _
  simp [Int.add_comm]

theorem mul_add (c a b : GaussInt) : c * (a + b) = c * a + c * b := by
  cases c with | mk cr ci =>
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  show GaussInt.mk (cr * (ar + br) - ci * (ai + bi)) (cr * (ai + bi) + ci * (ar + br)) =
       GaussInt.mk ((cr * ar - ci * ai) + (cr * br - ci * bi))
                   ((cr * ai + ci * ar) + (cr * bi + ci * br))
  simp only [GaussInt.mk.injEq, Int.mul_add]
  omega

theorem ofInt_add (x y : Int) : ofInt (x + y) = ofInt x + ofInt y := by
  unfold ofInt
  show GaussInt.mk (x + y) 0 = GaussInt.mk (x + y) (0 + 0)
  rfl

theorem ofInt_mul (x y : Int) : ofInt (x * y) = ofInt x * ofInt y := by
  unfold ofInt
  show GaussInt.mk (x * y) 0 = GaussInt.mk (x * y - 0 * 0) (x * 0 + 0 * y)
  simp

theorem conj_ofInt (x : Int) : conj (ofInt x) = ofInt x := rfl

theorem mul_assoc (a b c : GaussInt) : (a * b) * c = a * (b * c) := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  cases c with | mk cr ci =>
  show GaussInt.mk ((ar * br - ai * bi) * cr - (ar * bi + ai * br) * ci)
                   ((ar * br - ai * bi) * ci + (ar * bi + ai * br) * cr) =
       GaussInt.mk (ar * (br * cr - bi * ci) - ai * (br * ci + bi * cr))
                   (ar * (br * ci + bi * cr) + ai * (br * cr - bi * ci))
  simp only [GaussInt.mk.injEq, Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
  omega

theorem mul_comm (a b : GaussInt) : a * b = b * a := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  show GaussInt.mk (ar * br - ai * bi) (ar * bi + ai * br) =
       GaussInt.mk (br * ar - bi * ai) (br * ai + bi * ar)
  simp [Int.mul_comm, Int.add_comm]

theorem one_mul (a : GaussInt) : (1 : GaussInt) * a = a := by
  cases a with | mk ar ai =>
  show GaussInt.mk (1 * ar - 0 * ai) (1 * ai + 0 * ar) = GaussInt.mk ar ai
  simp

theorem mul_one (a : GaussInt) : a * (1 : GaussInt) = a := by
  rw [mul_comm, one_mul]

theorem mul_zero (a : GaussInt) : a * (0 : GaussInt) = 0 := by
  cases a with | mk ar ai =>
  show GaussInt.mk (ar * 0 - ai * 0) (ar * 0 + ai * 0) = GaussInt.mk 0 0
  simp

end GaussInt

/-- Binary vector dot product `u · v ∈ 𝔽_2`. -/
def f2Dot {n : Nat} (u v : Fin n → Fp 2) : Fp 2 :=
  finSum (fun i : Fin n => u i * v i)

/-- Binary matrix-vector product `(Γ u)_i = ∑_j Γ_{i, j} u_j ∈ 𝔽_2`. -/
def f2MatVec {n : Nat} (Γ : Fin n → Fin n → Fp 2) (u : Fin n → Fp 2) : Fin n → Fp 2 :=
  fun i => finSum (fun j : Fin n => Γ i j * u j)

/-- Simple undirected graph predicate on `n` vertices (`Γ_{i,i} = 0` and `Γ_{i,j} = Γ_{j,i}`). -/
def IsSimpleGraph {n : Nat} (Γ : Fin n → Fin n → Fp 2) : Prop :=
  (∀ i : Fin n, Γ i i = 0) ∧ (∀ i j : Fin n, Γ i j = Γ j i)

/-- Exact sign character `(-1)^b ∈ {1, -1} ⊂ ℤ` on `𝔽_2`. -/
def signFp2 (b : Fp 2) : Int :=
  if b.val == 0 then 1 else -1

theorem signFp2_add (a b : Fp 2) : signFp2 (a + b) = signFp2 a * signFp2 b := by
  revert a b; decide

theorem signFp2_self (a : Fp 2) : signFp2 a * signFp2 a = 1 := by
  revert a; decide

/-- Upper-triangular graph quadratic form `q_Γ(x) = ∑_{i < j} Γ_{i, j} x_i x_j ∈ 𝔽_2`. -/
def graphQuadForm {n : Nat} (Γ : Fin n → Fin n → Fp 2) (x : Fin n → Fp 2) : Fp 2 :=
  finSum (fun i : Fin n =>
    finSum (fun j : Fin n =>
      if i.val < j.val then Γ i j * (x i * x j) else 0))

/-- **Exact Graph Quadratic Form Polarization Identity:**
    For every simple graph `Γ`, `q_Γ(x + u) = q_Γ(x) + q_Γ(u) + (Γ u) · x` in `𝔽_2`! -/
theorem graphQuadForm_add {n : Nat} {Γ : Fin n → Fin n → Fp 2} (hG : IsSimpleGraph Γ)
    (x u : Fin n → Fp 2) :
    graphQuadForm Γ (fun i => x i + u i) =
    graphQuadForm Γ x + graphQuadForm Γ u + f2Dot (f2MatVec Γ u) x := by
  have expand_F2 : ∀ (g a b c d : Fp 2),
      g * ((a + b) * (c + d)) = (g * (a * c) + g * (b * d)) + (g * (b * c) + g * (a * d)) := by
    decide
  unfold graphQuadForm
  have h1 : (fun i : Fin n => finSum (fun j : Fin n =>
      if i.val < j.val then Γ i j * ((x i + u i) * (x j + u j)) else 0)) =
      (fun i : Fin n =>
        (finSum (fun j : Fin n => if i.val < j.val then Γ i j * (x i * x j) else 0) +
         finSum (fun j : Fin n => if i.val < j.val then Γ i j * (u i * u j) else 0)) +
        (finSum (fun j : Fin n => if i.val < j.val then Γ i j * (u i * x j) else 0) +
         finSum (fun j : Fin n => if i.val < j.val then Γ i j * (x i * u j) else 0))) := by
    funext i
    rw [← finSum_add, ← finSum_add, ← finSum_add]
    apply finSum_congr
    intro j
    by_cases hij : i.val < j.val
    · simp only [hij, ↓reduceIte]
      exact expand_F2 (Γ i j) (x i) (u i) (x j) (u j)
    · simp [hij, QField.add_zero]
  rw [h1, finSum_add, finSum_add, finSum_add]
  apply congrArg₂ HAdd.hAdd rfl
  -- Swap `(i, j)` ONLY in the first cross sum (`i < j`), keeping `(j, i)` (`j < i`) in the second!
  rw [finSum_comm (fun i j : Fin n => if i.val < j.val then Γ i j * (u i * x j) else 0)]
  unfold f2Dot f2MatVec
  rw [← finSum_add]
  apply finSum_congr
  intro j
  rw [← finSum_add, ← finSum_mul_right]
  apply finSum_congr
  intro i
  by_cases hlt : i.val < j.val
  · have hnot : ¬ (j.val < i.val) := by omega
    simp only [hlt, hnot, ↓reduceIte, QField.add_zero]
    rw [hG.2 i j, QField.mul_assoc]
  · by_cases hgt : j.val < i.val
    · simp only [hlt, hgt, ↓reduceIte, QField.zero_add]
      rw [QField.mul_comm (x j) (u i), QField.mul_assoc]
    · have hij : i = j := Fin.ext (by omega)
      subst hij
      simp [Nat.lt_irrefl, hG.1 i, QField.zero_mul, QField.add_zero]

/-! ### Boolean Hypercube Summation & Character Cancellation -/

def snocBit {n : Nat} (x : Fin n → Fp 2) (b : Fp 2) : Fin (n + 1) → Fp 2 :=
  fun i => if h : i.val < n then x ⟨i.val, h⟩ else b

/-- Exact sum `∑_{x ∈ 𝔽_2^n} f(x)` over all `2^n` computational basis states. -/
def hypercubeSum {α : Type} [Zero α] [Add α] : {n : Nat} → ((Fin n → Fp 2) → α) → α
  | 0, f => f (fun i => Fin.elim0 i)
  | n + 1, f =>
    hypercubeSum (fun x : Fin n → Fp 2 => f (snocBit x 0)) +
    hypercubeSum (fun x : Fin n → Fp 2 => f (snocBit x 1))

theorem hypercubeSum_congr {α : Type} [Zero α] [Add α] {n : Nat}
    {f g : (Fin n → Fp 2) → α} (h : ∀ x, f x = g x) :
    hypercubeSum f = hypercubeSum g := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    simp only [hypercubeSum]
    rw [ih (fun x => h _), ih (fun x => h _)]

theorem hypercubeSum_gauss_mul_left {n : Nat} (c : GaussInt) (f : (Fin n → Fp 2) → GaussInt) :
    hypercubeSum (fun x => c * f x) = c * hypercubeSum f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [hypercubeSum]
    rw [ih, ih, ← GaussInt.mul_add]

theorem hypercubeSum_ofInt {n : Nat} (f : (Fin n → Fp 2) → Int) :
    hypercubeSum (fun x => GaussInt.ofInt (f x)) = GaussInt.ofInt (hypercubeSum f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [hypercubeSum]
    rw [ih, ih, GaussInt.ofInt_add]

/-- **Boolean Character Orthogonality Theorem:**
    `∑_{x ∈ 𝔽_2^n} (-1)^{w · x} = 2^n` if `w = 0`, and `0` otherwise! -/
theorem hypercubeSum_character : {n : Nat} → (w : Fin n → Fp 2) →
    hypercubeSum (fun x : Fin n → Fp 2 => signFp2 (f2Dot w x)) =
    if (∀ i : Fin n, w i = 0) then ((2 ^ n : Nat) : Int) else 0
  | 0, w => by
    have hall : ∀ i : Fin 0, w i = 0 := fun i => Fin.elim0 i
    rw [if_pos hall]
    rfl
  | n + 1, w => by
    let w' : Fin n → Fp 2 := fun i => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let wn : Fp 2 := w ⟨n, Nat.lt_succ_self n⟩
    have hdot : ∀ (x : Fin n → Fp 2) (b : Fp 2),
        f2Dot w (snocBit x b) = f2Dot w' x + wn * b := by
      intro x b
      unfold f2Dot
      simp only [finSum]
      apply congrArg₂ HAdd.hAdd
      · apply finSum_congr
        intro i
        simp [snocBit, i.isLt, w']
      · simp [snocBit, wn]
    have hint_mul : ∀ {m : Nat} (g : (Fin m → Fp 2) → Int) (c : Int),
        hypercubeSum (fun x => g x * c) = hypercubeSum g * c := by
      intro m
      induction m with
      | zero => intros; rfl
      | succ m ihm =>
        intro g c
        simp only [hypercubeSum]
        rw [ihm, ihm, Int.add_mul]
    simp only [hypercubeSum]
    have hs0 : hypercubeSum (fun x : Fin n → Fp 2 => signFp2 (f2Dot w (snocBit x 0))) =
               hypercubeSum (fun x : Fin n → Fp 2 => signFp2 (f2Dot w' x)) := by
      apply hypercubeSum_congr
      intro x
      rw [hdot x 0, QField.mul_zero, QField.add_zero]
    have hs1 : hypercubeSum (fun x : Fin n → Fp 2 => signFp2 (f2Dot w (snocBit x 1))) =
               hypercubeSum (fun x : Fin n → Fp 2 => signFp2 (f2Dot w' x)) * signFp2 wn := by
      have hc : (fun x : Fin n → Fp 2 => signFp2 (f2Dot w (snocBit x 1))) =
                (fun x : Fin n → Fp 2 => signFp2 (f2Dot w' x) * signFp2 wn) := by
        funext x
        rw [hdot x 1, QField.mul_one, signFp2_add]
      rw [hc, hint_mul]
    rw [hs0, hs1, hypercubeSum_character w']
    have hfp2_ne0 : ∀ x : Fp 2, x ≠ 0 → x = 1 := by decide
    by_cases hwn0 : wn = 0
    · have hsign0 : signFp2 wn = 1 := by rw [hwn0]; rfl
      rw [hsign0, Int.mul_one]
      by_cases hall' : ∀ i : Fin n, w' i = 0
      · have hall : ∀ i : Fin (n + 1), w i = 0 := by
          intro ⟨k, hk⟩
          by_cases hkn : k = n
          · subst hkn; exact hwn0
          · exact hall' ⟨k, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkn⟩
        rw [if_pos hall', if_pos hall, Nat.pow_succ]
        omega
      · have hnot : ¬ (∀ i : Fin (n + 1), w i = 0) :=
          fun hall => hall' (fun i => hall ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        rw [if_neg hall', if_neg hnot]
        rfl
    · have hwn1 : wn = 1 := hfp2_ne0 wn hwn0
      have hsign1 : signFp2 wn = -1 := by rw [hwn1]; rfl
      have hnot : ¬ (∀ i : Fin (n + 1), w i = 0) := fun hall => hwn0 (hall ⟨n, Nat.lt_succ_self n⟩)
      rw [hsign1, if_neg hnot]
      omega

/-! ### Exact `n`-Qubit CWS Wavefunctions, Pauli Operators & Knill–Laflamme Theorem -/

/-- Exact unnormalized `n`-qubit state vector in `ℂ^{2^n}` with amplitudes in `ℤ[i]`. -/
abbrev QubitState (n : Nat) := (Fin n → Fp 2) → GaussInt

/-- Exact Hermitian inner product `⟨φ | ψ⟩ = ∑_{x ∈ 𝔽_2^n} conj(φ(x)) · ψ(x) ∈ ℤ[i]`. -/
def stateInner {n : Nat} (φ ψ : QubitState n) : GaussInt :=
  hypercubeSum (fun x => GaussInt.conj (φ x) * ψ x)

/-- Exact CWS basis state `|ψ_c⟩ = 2^{n/2} Z^c |G⟩`, i.e. `ψ_c(x) = (-1)^{c · x + q_Γ(x)}`. -/
def cwsBasisState {n : Nat} (Γ : Fin n → Fin n → Fp 2) (c : Fin n → Fp 2) : QubitState n :=
  fun x => GaussInt.ofInt (signFp2 (f2Dot c x + graphQuadForm Γ x))

/-- Exact `n`-qubit Pauli action `(i^s X^u Z^v ψ)(x) = i^s (-1)^{v · (x + u)} ψ(x + u)`
    (covering all `4^n` Pauli operators up to global fourth-root phase `i^s`, including `Y_j = i X_j Z_j`). -/
def pauliAct {n : Nat} (s : Fin 4) (E : SympVec (Fp 2) n) (ψ : QubitState n) : QubitState n :=
  fun x =>
    GaussInt.iPow s *
    GaussInt.ofInt (signFp2 (f2Dot E.z (fun i => x i + E.x i))) *
    ψ (fun i => x i + E.x i)

/-- Classicalized graph-state error map `Cl_Γ(X^u Z^v) = v + Γ u ∈ 𝔽_2^n`. -/
def classicalizeError {n : Nat} (Γ : Fin n → Fin n → Fp 2) (E : SympVec (Fp 2) n) : Fin n → Fp 2 :=
  fun i => E.z i + f2MatVec Γ E.x i

/-- Combinatorial CWS Cayley-graph independent-set + degenerate hyperplane criterion for `((n, K, d))_2`:
    1. `Γ` is a simple graph,
    2. `c_0, ..., c_{K-1} ∈ 𝔽_2^n` are `K` pairwise distinct binary codewords,
    3. Off-diagonal (`1 ≤ wt(E) < d`, `a ≠ b`): `c_a + c_b ≠ Cl_Γ(E)`,
    4. Diagonal (`1 ≤ wt(E) < d`, `Cl_Γ(E) = 0`): `c_a · u = c_b · u` for all `a, b` (single affine hyperplane). -/
def IsValidCWSCode {n K : Nat} (d : Nat)
    (Γ : Fin n → Fin n → Fp 2)
    (codewords : Fin K → (Fin n → Fp 2)) : Prop :=
  IsSimpleGraph Γ ∧
  (∀ a b : Fin K, a ≠ b → codewords a ≠ codewords b) ∧
  (∀ E : SympVec (Fp 2) n, 1 ≤ sympWeight E → sympWeight E < d →
    (∀ a b : Fin K, a ≠ b → (fun i => codewords a i + codewords b i) ≠ classicalizeError Γ E) ∧
    ((∀ i : Fin n, classicalizeError Γ E i = 0) →
      ∀ a b : Fin K, f2Dot (codewords a) E.x = f2Dot (codewords b) E.x))

/-- Exact Quantum-Mechanical Knill–Laflamme Error-Detection Conditions on `{|ψ_a⟩}_{a < K}`:
    1. Pairwise orthogonal & equal positive norm `⟨ψ_a | ψ_b⟩ = 2^n δ_{a, b}`,
    2. For every `n`-qubit Pauli operator `P = i^s X^u Z^v` of weight `< d`, there exists a scalar
       `λ_P ∈ ℤ[i]` independent of `a, b` such that `⟨ψ_a | P | ψ_b⟩ = λ_P δ_{a, b}`! -/
def SatisfiesKnillLaflamme {n K : Nat} (d : Nat) (ψ : Fin K → QubitState n) : Prop :=
  (∀ a b : Fin K, stateInner (ψ a) (ψ b) =
    if a = b then GaussInt.ofInt ((2 ^ n : Nat) : Int) else 0) ∧
  (∀ (s : Fin 4) (E : SympVec (Fp 2) n), sympWeight E < d →
    ∃ lam : GaussInt, ∀ a b : Fin K,
      stateInner (ψ a) (pauliAct s E (ψ b)) = if a = b then lam else 0)

/-- Core matrix-element evaluation lemma for `<ψ_{c_a} | i^s X^u Z^v | ψ_{c_b}>`. -/
theorem cws_pauli_matrix_element {n : Nat} {Γ : Fin n → Fin n → Fp 2} (hG : IsSimpleGraph Γ)
    (ca cb : Fin n → Fp 2) (s : Fin 4) (E : SympVec (Fp 2) n) :
    stateInner (cwsBasisState Γ ca) (pauliAct s E (cwsBasisState Γ cb)) =
    (GaussInt.iPow s * GaussInt.ofInt (signFp2 (f2Dot E.z E.x + f2Dot cb E.x + graphQuadForm Γ E.x))) *
    (if (∀ i : Fin n, ca i + cb i + classicalizeError Γ E i = 0) then
       GaussInt.ofInt ((2 ^ n : Nat) : Int)
     else 0) := by
  have f2_cancel : ∀ (qa cx ezx cbx : Fp 2) (ezu cbu qu gux : Fp 2),
      (cx + qa) + ((ezx + ezu) + ((cbx + cbu) + ((qa + qu) + gux))) =
      (ezu + cbu + qu) + (cx + cbx + ezx + gux) := by
    decide
  have f2Dot_add_right : ∀ (w y z : Fin n → Fp 2),
      f2Dot w (fun i => y i + z i) = f2Dot w y + f2Dot w z := by
    intro w y z
    unfold f2Dot
    rw [← finSum_add]
    exact finSum_congr (fun i => QField.left_distrib (w i) (y i) (z i))
  have f2Dot_add_left : ∀ (w₁ w₂ y : Fin n → Fp 2),
      f2Dot (fun i => w₁ i + w₂ i) y = f2Dot w₁ y + f2Dot w₂ y := by
    intro w₁ w₂ y
    unfold f2Dot
    rw [← finSum_add]
    exact finSum_congr (fun i => QField.right_distrib (w₁ i) (w₂ i) (y i))
  unfold stateInner cwsBasisState pauliAct
  have hterm : (fun x : Fin n → Fp 2 =>
      GaussInt.conj (GaussInt.ofInt (signFp2 (f2Dot ca x + graphQuadForm Γ x))) *
      (GaussInt.iPow s * GaussInt.ofInt (signFp2 (f2Dot E.z (fun i => x i + E.x i))) *
       GaussInt.ofInt (signFp2 (f2Dot cb (fun i => x i + E.x i) + graphQuadForm Γ (fun i => x i + E.x i))))) =
      (fun x : Fin n → Fp 2 =>
        (GaussInt.iPow s * GaussInt.ofInt (signFp2 (f2Dot E.z E.x + f2Dot cb E.x + graphQuadForm Γ E.x))) *
        GaussInt.ofInt (signFp2 (f2Dot (fun i => ca i + cb i + classicalizeError Γ E i) x))) := by
    funext x
    rw [GaussInt.conj_ofInt, GaussInt.mul_assoc (GaussInt.iPow s), ← GaussInt.ofInt_mul, ← signFp2_add,
        GaussInt.mul_comm (GaussInt.ofInt (signFp2 (f2Dot ca x + graphQuadForm Γ x))),
        GaussInt.mul_assoc (GaussInt.iPow s), ← GaussInt.ofInt_mul,
        Int.mul_comm _ (signFp2 (f2Dot ca x + graphQuadForm Γ x)), ← signFp2_add]
    rw [f2Dot_add_right E.z x E.x, f2Dot_add_right cb x E.x, graphQuadForm_add hG x E.x]
    have hphase := f2_cancel (graphQuadForm Γ x) (f2Dot ca x) (f2Dot E.z x) (f2Dot cb x)
                             (f2Dot E.z E.x) (f2Dot cb E.x) (graphQuadForm Γ E.x) (f2Dot (f2MatVec Γ E.x) x)
    rw [hphase, signFp2_add, GaussInt.ofInt_mul, ← GaussInt.mul_assoc]
    apply congrArg (fun t => _ * GaussInt.ofInt (signFp2 t))
    unfold classicalizeError
    rw [f2Dot_add_left, f2Dot_add_left, f2Dot_add_left, ← QField.add_assoc]
  rw [hterm, hypercubeSum_gauss_mul_left, hypercubeSum_ofInt, hypercubeSum_character]
  split
  · rfl
  · rfl

/-- **`cws_knill_laflamme` (Formal CWS Graph-State Knill–Laflamme Soundness Theorem):**
    Every `((n, K, d))_2` CWS code `(Γ, codewords)` satisfying the binary Cayley-graph
    independent-set and degenerate hyperplane conditions (`IsValidCWSCode d Γ codewords`)
    yields `K` exact `n`-qubit quantum states `ψ_a = cwsBasisState Γ (codewords a)` satisfying
    the complete quantum-mechanical Knill–Laflamme error-detection conditions up to distance `d`! -/
theorem cws_knill_laflamme {n K d : Nat}
    (Γ : Fin n → Fin n → Fp 2)
    (codewords : Fin K → (Fin n → Fp 2))
    (hvalid : IsValidCWSCode d Γ codewords) :
    SatisfiesKnillLaflamme d (fun a => cwsBasisState Γ (codewords a)) := by
  rcases hvalid with ⟨hG, hdistinct, herrors⟩
  have f2_add_self : ∀ x : Fp 2, x + x = 0 := by decide
  have f2_eq_of_add_zero : ∀ x y : Fp 2, x + y = 0 → x = y := by decide
  have hzero_x : (0 : SympVec (Fp 2) n).x = (fun _ => 0) := rfl
  have hzero_z : (0 : SympVec (Fp 2) n).z = (fun _ => 0) := rfl
  have hcl0 : ∀ i : Fin n, classicalizeError Γ 0 i = 0 := by
    intro i
    unfold classicalizeError f2MatVec
    rw [hzero_x, hzero_z, QField.zero_add]
    rw [finSum_congr (g := fun _ => 0)]
    · exact finSum_zero n
    · intro j; exact QField.mul_zero (Γ i j)
  have hz1 : f2Dot (0 : SympVec (Fp 2) n).z (0 : SympVec (Fp 2) n).x = 0 := by
    rw [hzero_x, hzero_z]; unfold f2Dot
    rw [finSum_congr (g := fun _ => 0)]
    · exact finSum_zero n
    · intro _; exact QField.zero_mul 0
  have hz2 : ∀ c : Fin n → Fp 2, f2Dot c (0 : SympVec (Fp 2) n).x = 0 := by
    intro c; rw [hzero_x]; unfold f2Dot
    rw [finSum_congr (g := fun _ => 0)]
    · exact finSum_zero n
    · intro i; exact QField.mul_zero (c i)
  have hz3 : graphQuadForm Γ (0 : SympVec (Fp 2) n).x = 0 := by
    rw [hzero_x]; unfold graphQuadForm
    rw [finSum_congr (g := fun _ => 0)]
    · exact finSum_zero n
    · intro i
      rw [finSum_congr (g := fun _ => 0)]
      · exact finSum_zero n
      · intro j
        rw [QField.mul_zero, QField.mul_zero]
        split <;> rfl
  constructor
  · -- 1. Exact Orthonormality `<ψ_a | ψ_b> = 2^n δ_{a, b}` (Pauli `I = i^0 X^0 Z^0`)
    intro a b
    have hid : cwsBasisState Γ (codewords b) = pauliAct ⟨0, by decide⟩ 0 (cwsBasisState Γ (codewords b)) := by
      funext x
      unfold pauliAct
      rw [hzero_x, hzero_z]
      have h0x : (fun i : Fin n => x i + (0 : Fp 2)) = x := funext (fun i => QField.add_zero (x i))
      rw [h0x]
      have hzd : f2Dot (fun _ : Fin n => (0 : Fp 2)) x = 0 := by
        unfold f2Dot
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero n
        · intro i; exact QField.zero_mul (x i)
      rw [hzd]
      change _ = (1 : GaussInt) * (1 : GaussInt) * _
      rw [GaussInt.one_mul, GaussInt.one_mul]
    dsimp only
    conv => lhs; arg 2; rw [hid]
    rw [cws_pauli_matrix_element hG, hz1, hz2 (codewords b), hz3]
    have hphase0 : GaussInt.iPow ⟨0, by decide⟩ * GaussInt.ofInt (signFp2 (0 + 0 + 0)) = 1 := rfl
    rw [hphase0, GaussInt.one_mul]
    by_cases hab : a = b
    · subst hab
      have hall : ∀ i : Fin n, codewords a i + codewords a i + classicalizeError Γ 0 i = 0 := by
        intro i; rw [f2_add_self, hcl0 i, QField.add_zero]
      rw [if_pos hall, if_pos rfl]
    · have hnot : ¬ (∀ i : Fin n, codewords a i + codewords b i + classicalizeError Γ 0 i = 0) := by
        intro hall
        apply hdistinct a b hab
        funext i
        have hi := hall i
        rw [hcl0 i, QField.add_zero] at hi
        exact f2_eq_of_add_zero _ _ hi
      rw [if_neg hnot, if_neg hab]
  · -- 2. Exact Knill–Laflamme Error-Detection for all `wt(E) < d`!
    intro s E hwt
    by_cases hE0 : sympWeight E = 0
    · -- Weight-0 case (`E = 0`): `P = i^s I` has eigenvalue `λ = i^s · 2^n`!
      have hEq0 : E = 0 := (sympWeight_eq_zero_iff E).mp hE0
      subst hEq0
      refine ⟨GaussInt.iPow s * GaussInt.ofInt ((2 ^ n : Nat) : Int), fun a b => ?_⟩
      rw [cws_pauli_matrix_element hG, hz1, hz2 (codewords b), hz3]
      have hsgn1 : GaussInt.ofInt (signFp2 (0 + 0 + 0)) = 1 := rfl
      rw [hsgn1, GaussInt.mul_one]
      by_cases hab : a = b
      · subst hab
        have hall : ∀ i : Fin n, codewords a i + codewords a i + classicalizeError Γ 0 i = 0 := by
          intro i; rw [f2_add_self, hcl0 i, QField.add_zero]
        rw [if_pos hall, if_pos rfl]
      · have hnot : ¬ (∀ i : Fin n, codewords a i + codewords b i + classicalizeError Γ 0 i = 0) := by
          intro hall
          apply hdistinct a b hab
          funext i
          have hi := hall i
          rw [hcl0 i, QField.add_zero] at hi
          exact f2_eq_of_add_zero _ _ hi
        rw [if_neg hnot, if_neg hab, GaussInt.mul_zero]
    · -- Nontrivial Pauli error `1 ≤ wt(E) < d`!
      have hwt1 : 1 ≤ sympWeight E := by omega
      rcases herrors E hwt1 hwt with ⟨hoff, hdiag⟩
      by_cases hcl_zero : ∀ i : Fin n, classicalizeError Γ E i = 0
      · -- Degenerate error (`Cl_Γ(E) = 0`):
        by_cases hK : 0 < K
        · let a₀ : Fin K := ⟨0, hK⟩
          let lam : GaussInt :=
            (GaussInt.iPow s *
             GaussInt.ofInt (signFp2 (f2Dot E.z E.x + f2Dot (codewords a₀) E.x + graphQuadForm Γ E.x))) *
            GaussInt.ofInt ((2 ^ n : Nat) : Int)
          refine ⟨lam, fun a b => ?_⟩
          rw [cws_pauli_matrix_element hG]
          by_cases hab : a = b
          · subst hab
            have hall : ∀ i : Fin n, codewords a i + codewords a i + classicalizeError Γ E i = 0 := by
              intro i; rw [f2_add_self, hcl_zero i, QField.add_zero]
            rw [if_pos hall, if_pos rfl]
            have hpar : f2Dot (codewords a) E.x = f2Dot (codewords a₀) E.x := hdiag hcl_zero a a₀
            unfold lam
            rw [hpar]
          · have hnot : ¬ (∀ i : Fin n, codewords a i + codewords b i + classicalizeError Γ E i = 0) := by
              intro hall
              apply hoff a b hab
              funext i
              exact f2_eq_of_add_zero (codewords a i + codewords b i) (classicalizeError Γ E i) (hall i)
            rw [if_neg hnot, if_neg hab, GaussInt.mul_zero]
        · have hK0 : K = 0 := by omega
          subst hK0
          exact ⟨0, fun a => Fin.elim0 a⟩
      · -- Nondegenerate error (`Cl_Γ(E) ≠ 0`): `λ_P = 0` identically!
        refine ⟨0, fun a b => ?_⟩
        rw [cws_pauli_matrix_element hG]
        by_cases hab : a = b
        · subst hab
          have hnot : ¬ (∀ i : Fin n, codewords a i + codewords a i + classicalizeError Γ E i = 0) := by
            intro hall
            apply hcl_zero
            intro i
            have hi := hall i
            rw [f2_add_self, QField.zero_add] at hi
            exact hi
          rw [if_neg hnot, if_pos rfl, GaussInt.mul_zero]
        · have hnot : ¬ (∀ i : Fin n, codewords a i + codewords b i + classicalizeError Γ E i = 0) := by
            intro hall
            apply hoff a b hab
            funext i
            exact f2_eq_of_add_zero _ _ (hall i)
          rw [if_neg hnot, if_neg hab, GaussInt.mul_zero]

end QecCert

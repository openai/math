module

public import OAI.ArithmeticGeometry.Langlands.FF.Theta

/-!
# FF weights for the Padé obstruction

Shorthand for rational weight data and the associated section predicate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands.FF

structure Grade where
  h : ℕ
  d : ℕ
  pos : 0 < h

namespace Grade

variable (w : Grade)

def slope : ℝ := w.d / (w.h : ℝ)

lemma nn : 0 ≤ w.slope := by unfold slope; positivity

lemma mul_h : w.slope * w.h = w.d :=
  div_mul_cancel₀ _ (by exact_mod_cast w.pos.ne')

/-- Shift weight up by r. -/
def up (r : ℕ) : Grade := ⟨w.h, w.h*r+w.d, w.pos⟩

lemma slope_up (r : ℕ) : (w.up r).slope = w.slope + r := by
  have hp : (w.h : ℝ) ≠ 0 := by exact_mod_cast w.pos.ne'
  simp only [up, slope, Nat.cast_add, Nat.cast_mul]
  rw [add_div, mul_div_cancel_left₀ _ hp, add_comm]

def nat (r : ℕ) : Grade := ⟨1, r, by decide⟩

lemma slope_nat (r : ℕ) : (nat r).slope = r := by simp [nat, slope]

end Grade

variable [Theory] {p : ℕ} [Fact p.Prime]

section
variable (p)

abbrev Ann (I : Region) := Bt p (Cp p) I

abbrev Plus := Ann p .allPlus

abbrev T : Plus p := t ..

end

/-- Global restriction. -/
abbrev restrict (I : Region) : Plus p →ₐ[ℚ_[p]] Ann p I :=
  B.res p _ (Region.le_allPlus _)

/-- Global Frobenius power. -/
def twist (i : ℕ) : Plus p →ₐ[ℚ_[p]] Plus p :=
  (B.frob p _ ^ i).toAlgHom

/-- Global Frobenius power followed by restriction. -/
def sheet (I : Region) (i : ℕ) : Plus p →ₐ[ℚ_[p]] Ann p I :=
  (restrict I).comp (twist i)

lemma twist_zero (x : Plus p) : twist 0 x = x := rfl

lemma twist_one (x : Plus p) : twist 1 x = B.frob p _ x := by
  unfold twist
  rw [pow_one]
  rfl

lemma twist_add (i j : ℕ) (x : Plus p) : twist (i+j) x = twist i (twist j x) := by
  unfold twist
  rw [pow_add]
  rfl

variable [Theta] [TLaws] in
lemma twist_T (i : ℕ) : twist i (T p) = p^i * T p := by
  induction i with
  | zero => rw [twist_zero, pow_zero, one_mul]
  | succ i ih =>
    rw [twist_add, twist_one, frob_t, map_mul, map_natCast, ih, ← mul_assoc, pow_succ']

/-- A section of the given rational weight. -/
def Eig (w : Grade) (x : Plus p) : Prop :=
  twist w.h x = p^w.d * x

namespace Eig

variable {w : Grade} {x y : Plus p}

theorem zero : Eig w (0 : Plus p) := by simp [Eig]

theorem add (hx : Eig w x) (hy : Eig w y) : Eig w (x+y) := by
  rw [Eig, map_add, hx, hy, mul_add]

theorem sub (hx : Eig w x) (hy : Eig w y) : Eig w (x-y) := by
  rw [Eig, map_sub, hx, hy, mul_sub]

theorem smul (hx : Eig w x) (a : ℚ_[p]) : Eig w (a • x) := by
  rw [Eig, map_smul, hx, mul_smul_comm]

theorem sum {ι : Type} (s : Finset ι) (f : ι → Plus p) (h : ∀ i ∈ s, Eig w (f i)) :
    Eig w (∑ i ∈ s, f i) := by
  rw [Eig, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl h

variable [Theta] [TLaws]

theorem up (hx : Eig w x) (r : ℕ) : Eig (w.up r) (T p ^ r * x) := by
  simp only [Eig, Grade.up, map_mul, map_pow, twist_T]
  rw [mul_pow, hx, pow_add, pow_mul, mul_mul_mul_comm]

theorem T_pow (r : ℕ) : Eig (.nat r) (T p ^ r) := by
  simp only [Eig, Grade.nat, map_pow, twist_T, pow_one, mul_pow]

end Eig

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

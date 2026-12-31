module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Spools
public import OAI.NumberTheory.Langlands.TiltOfCp
public import OAI.NumberTheory.Langlands.Ainf.Gauss

/-!
# Auxiliary radial stripes for the Hermite experiment

Coefficients are given as families for **each** index in [1,p], the
relative valuation scale on the energy shell. No regularity. They are used
by sampling at finitely many values (per tick), so that actual relative
scale never exceeds the sampled value and the discrepancies tend to zero.
They are plain, i.e., independent of markers.

This file also defines `fuel`, the baseline scale used across **both**
phases and for either side.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Run

open Filter

variable (r : Run)

/-- Baseline energy at unit widths `u` (first-window width `W`).
Thus energy per unit temperature has value range from the baseline
at `u = 1` to p times that. -/
def fuel (W u : ℕ → PosReal) (i : ℕ) : ℝ :=
  u i / (W i * ((r.dial i).Z : ℝ))

lemma fuel_pos (W u : ℕ → PosReal) (i : ℕ) : 0 < r.fuel W u i :=
  div_pos (u i).2 (mul_pos (W i).2 (Nat.cast_pos.mpr (r.dial i).Z_pos))

lemma fuel_primary (W : ℕ → PosReal) (w : Window) :
    r.fuel W (r.primary W w).u = r.energy w := by
  funext i
  have hu : ((r.primary W w).u i : ℝ) = W i / (r.win w i : ℝ) := by
    rw [← primary_value, primary_width]
    rfl
  rw [fuel, hu, div_div, mul_left_comm, ← div_div, div_self (W i).2.ne']
  rw [energy, Dial.energy, Nat.cast_mul, one_div]

/-- Relative scale. -/
abbrev Radius := Set.Icc 1 (r.P.p : ℝ)

/-- Stripe data, one scalar array. -/
abbrev Stripe := ℕ → r.Radius → AinfC r.P.p

namespace Stripe

open ArithmeticGeometry.Langlands

variable (a : ℕ → ℝ)

/-- Shallow at Gauss scales. Ensures invertibility horizontally. -/
def Soft (z : r.Stripe) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in UFrame.omega.f, ∀ v : r.Radius,
    Ainf.Low (r.n i / a i) (z i v) (ε * r.n i)

/-- Invisible at temperature one in macro units. -/
def Nil (z : r.Stripe) : Prop :=
  ∀ᶠ i in UFrame.omega.f, ∀ v : r.Radius,
    ∃ x : unitBall (Tilt r.P.p (Cp r.P.p)),
      Deep r.P.p x.val (v * a i) ∧ ∃ A B,
        z i v = WittVector.teichmuller r.P.p x * A + (r.P.p : AinfC r.P.p) ^ r.n i * B

/-- Teichmuller shifts by fraction c of energy (asymptotic). -/
def Teich (c : ℝ) (z : r.Stripe) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in UFrame.omega.f, ∀ v : r.Radius,
    ∃ x : unitBall (Tilt r.P.p (Cp r.P.p)),
      Deep r.P.p x.val ((c - ε) * (v * a i)) ∧
      Shallow r.P.p x.val ((c + ε) * (v * a i)) ∧
      z i v = WittVector.teichmuller r.P.p x

/-- Stripe constant by marker and by radius. -/
def num (u : ℕ → ℕ) : r.Stripe := fun i _ => u i

/-- Tag column: powers of the Kummer coordinate. -/
def column (u : ℕ → ℕ) : Matrix r.C.Tags Unit r.Stripe :=
  Matrix.of fun k _ => num r u ^ k.val

/-- Interpolator property at source. Acts along column, via row₀ T. -/
structure Emission (P T : Matrix r.C.Tags r.C.Tags r.Stripe) (u : ℕ → ℕ) : Prop where
  soft : Soft r a T.det
  nil (k l) : Nil r a (P k l - column r u k () * T 0 l)

/-- Interpolator property at target. Acts by fractional shift on all coordinates. -/
def Focus (P : Matrix r.C.Tags r.C.Tags r.Stripe) : Prop :=
  ∃ (z : r.Stripe) (T : Matrix r.C.Tags r.C.Tags r.Stripe),
    Soft r a T.det ∧
    Teich r a (1 - 1 / (r.C.m + 1 : ℝ)) z ∧
    ∀ k l, Nil r a (P k l - z * T k l)

end Stripe
end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Run

module

public import OAI.ArithmeticGeometry.Langlands.AinfBrackets
public import OAI.NumberTheory.Langlands.Digit.Period

/-!
# Universal denominator for sensor lattices

A single denominator for all the lifting applications at budget `T > 0`,
precision `m`. It is made to work for **all** fixed weight bounds `w` from
`CanLift`, by allocating a summable share of the cost to each. The allocation
is only made for `w < m`; the tail is cheap thanks to a crude whole-word
divisibility estimate (a factor `m` loss in the cost).

`s` is a static, reserved bracket depth (ensures shear deactivated at
small temperatures). All depths here in valuation units, temperatures
such as `T` in natural log units before shell radii.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Passive

open ArithmeticGeometry.Langlands

open Digit

variable (p : ℕ) [Fact p.Prime]

/-- Reserved depth in valuation units. -/
def reserve (T : ℝ) : ℚ :=
  Classical.epsilon fun s : ℚ => T / 4 < s * logP p ∧ s * logP p < T / 3

/-- Allocated share of reserved depth. -/
def share (w : ℕ) : ℝ := (1/2 : ℝ)^w / 4

/-- Target ratio for Frobenius shift. -/
def ratio (w : ℕ) : ℝ := share w / (2 * (w+1))

/-- Frobenius shift with scale `p^j` comparable to reserved depth. -/
def move (T : ℝ) (w : ℕ) : ℤ :=
  Classical.epsilon fun j : ℤ =>
    (p : ℝ)^j ≤ ratio w * reserve p T ∧ ratio w * reserve p T < (p : ℝ)^j * p

/-- Factor paid for weight bound w (`μ` of `WeightMonodromy.Lift.API` after shift and power). -/
def factor (T : ℝ) (w : ℕ) : AinfC p :=
  boxPhi p (move p T w) ((WittVector.teichmuller p (Tilt.eps p) - 1)^w)

/-- Universal denominator. -/
def den (T : ℝ) (m : ℕ) : AinfC p :=
  boxBracket p (reserve p T)^2 * ∏ w ∈ Finset.range m, factor p T w

/-- A sufficient ratio of budget to unit-temperature-speed
(temperature per valuation depth). -/
def cost (w c : ℕ) : ℝ :=
  max (4 * (p : ℝ) * (c+3)) (16 * (p : ℝ)^2 / ratio w)


/-- Exact first depth of the factor. -/
def portion (T : ℝ) (w : ℕ) : ℚ :=
  (p : ℚ)^move p T w * (w * ((p : ℚ)/(p-1)))

/-- Exact first depth of the denominator. -/
def toll (T : ℝ) (m : ℕ) : ℚ :=
  2 * reserve p T + ∑ w ∈ Finset.range m, portion p T w

/-- Remaining temperature in a fiber, clamped to be nonnegative
(no effect on slit for positive T). -/
def padding (T : ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  max (T * Real.exp (-u) - toll p T m * logP p) 0

end OAI.NumberTheory.Langlands.GaloisReciprocity.Passive

module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Mesh

/-!
# Box and budget scale

Common envelope `R` (roughly, log of the largest relevant prime, or
larger) and tolerance `τ`. The incidence estimates will have relative
error bounded by `R^200 * τ`. The exponent is very conservative;
the key point is linearity in `τ`.

`H` is the horizontal width and `d` the degree. There is no integrality
condition. Simultaneous scaling of H and d (and orders) has no effect on
what sides fit the scale; scaling all radii at once can also be compensated.
(The crude log-bounds should still hold.)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Real

structure Scale where
  R : ℝ
  τ : ℝ
  H : ℝ
  d : ℝ

namespace Scale

variable (s : Scale)

/-- Box volume. -/
def vol : ℝ := s.H * s.d

/-- Relative error bound. -/
def ε : ℝ := s.R ^ 200 * s.τ

/-- Maximum mesh size for fine incidence (with erasure). -/
def η : ℝ := exp (-4 * s.R)

structure Valid : Prop where
  large : 2 ^ 100 ≤ s.R
  τ_min : exp (-s.R) ≤ s.τ
  small : s.τ * s.R ^ 5 ≤ 1
  H_min : exp (-s.R) ≤ s.H
  H_max : s.H ≤ exp s.R
  d_min : exp (-s.R) ≤ s.d
  d_max : s.d ≤ exp s.R

variable {L : Type*}

/-- Low side fits the scale. -/
structure Low (Q : Side L) : Prop extends Q.Good where
  lo : -s.R ≤ Q.I.lo
  hi : Q.I.hi ≤ s.R
  span : exp Q.I.span ≤ s.R
  fit : (Q.lowOrd s.d)^2 * exp Q.I.hi ≤ s.τ * s.vol


/-- High side fits the scale. -/
structure High (Q : Side L) : Prop extends Q.Good where
  lo : -s.R ≤ Q.I.lo
  hi : Q.I.hi ≤ s.R
  fit : (Q.highOrd s.H)^2 * exp Q.I.hi ≤ s.τ * s.vol

/-- Additional fit condition for high-side erasure in a low-high pair. -/
def Strong (Q U : Side L) : Prop :=
  (U.highOrd s.H)^3 * exp U.I.hi ≤ s.τ^2 * s.vol * Q.lowOrd s.d

end Scale

namespace Meshed

variable {L ι : Type*}

/-- Quality requirement on a mesh: bounded count and small spans.
`R` is the envelope, `η` the maximum cell size. -/
structure Quality (Q : Meshed L ι) (R η : ℝ) : Prop where
  partition : Q.I.Partition Q.cell
  fine : Q.Fine η
  count : (Nat.card ι : ℝ) ≤ exp (100 * R)

end Meshed

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

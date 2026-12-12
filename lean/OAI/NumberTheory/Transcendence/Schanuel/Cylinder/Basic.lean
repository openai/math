module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.State

/-!
# Cylinder rule

Interface to calibration in a single cylindrical variable, for deriving
joint disk interpolation from axial disk interpolation.
-/

@[expose] public noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Cylinder

open Circuit CAT

/-- Analytic disk staying in the radius-`L` region in log-coordinate. -/
structure Sail (L : ℝ) (u : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ u (Metric.closedBall 0 1)
  bound : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖u z‖ ≤ L

section
variable {A : StateSpace} {X : Type} [AddCommGroup X]

/-- `x` capped loop within `d` of the data. -/
structure Models (d : ℝ) (u : Circle → A X) (x : C(Circle, A X)) : Prop where
  caps : ∀ z, StateSpace.Caps 0 1 (x z)
  close : ∀ z, dist (x z) (u z) ≤ d

/-- Approximately cylindrical field, near-vertical on analytic disks.
The error budget `d` is in physical StateSpace distance units; `L` is the allowed
radius in log-coordinate, `exp(-H)` the perturbation scale. -/
structure Cylindrical (d L H : ℝ) (g : Equiv.Perm X) (f : ℂ → A X) : Prop where
  caps : ∀ w, StateSpace.Caps 0 1 (f w)
  shift (w w' : ℂ) (n : ℤ) (hw : ‖w‖ ≤ L) (hw' : ‖w'‖ ≤ L)
      (hs : ‖w - w' - n * (2 * Real.pi * Complex.I)‖ ≤ Real.exp (-H)) :
      dist (f w) (run (g ^ n) (f w')) ≤ d
  vertical (u : ℂ → ℂ) (hu : Sail L u) :
    ∃ x : C(Circle, A X), Models d (fun z ↦ f (u z)) x ∧
      dist (wCenter x) (f (u 0)) ≤ d

end

/-- Cylinder estimate for a population of equipped arenas.

Informally: take a barrel at each circle point, with common generator;
sample at disk points for one disk, then again for another, with same center;
if loops model both samples, their W centers are close.
The barrels need not vary continuously on the circle. -/
def Rule (p : StateSpace → ℝ → Prop) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε →
  ∃ τ : ℝ, 0 < τ ∧ ∃ M : ℝ, 1 ≤ M ∧ ∃ H₀ : ℝ,
    ∀ H : ℝ, H₀ ≤ H →
    ∀ (A : StateSpace) (k : ℝ), 2 ≤ k → p A k →
    ∀ (X : Type) [AddCommGroup X] [Alphabet X], width X ≤ C * Real.log k →
    ∀ (g : Equiv.Perm X) (f : Circle → ℂ → A X),
      (∀ z, Cylindrical (τ * √(Real.log k)) (M * H) H g (f z)) →
    ∀ (u v : ℂ → ℂ), Sail (H / 2) u → Sail (H / 2) v → u 0 = v 0 →
    ∀ (x y : C(Circle, A X)),
      Models (τ * √(Real.log k)) (fun z ↦ f z (u z)) x →
      Models (τ * √(Real.log k)) (fun z ↦ f z (v z)) y →
      dist (wCenter x) (wCenter y) ≤ ε * √(Real.log k)

/-- ScaledFamily population supports the cylinder rule. -/
def Sturdy {ι : Type} (B : Growth.ScaledFamily ι) (k : ι → ℝ) : Prop :=
  ∃ p, Rule p ∧ ∀ i, p (B.arena i) (k i)

end OAI.NumberTheory.Transcendence.Schanuel.Cylinder

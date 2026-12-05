module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace OAI

/-!
# Propagation on two slit product blocks

This is the part of the localization proof that forces the regular equality orbit, as opposed
to either of the two singular orbits. We do this using only integral estimates. There is
a weighted Poincaré inequality on a pair of pants `P` charging only derivatives multiplied by
distance to the edge. We tensorize on each product `P × P`, allowing for the twist surgery:
control is needed on almost every fiber of the first pants and on a positive fraction (the
"safe set") of fibers of the second pants.

The two blocks are coupled by two seams, witnessing compares-the-same and compares-opposite
for the labels. A seam consists of a family of bridges. Each bridge is an interval on each
side and endpoint comparisons between sides. One only needs the measure of the bridges after
restriction and the energy bound in the direction along the bridge.
-/
@[expose] public section

noncomputable section

namespace Yamabe.Localization.Propagation

open Filter Set MeasureTheory
open scoped Topology

/-- Uniform upper bound on a pair of functions. No control of that bound as the pinching scale
varies is needed (only used for integrability). -/
def PairBound {X : Type} (f e : X → ℝ) : Prop :=
  ∃ C : ℝ, ∀ x, |f x| ≤ C ∧ 0 ≤ e x ∧ e x ≤ C

variable {P : Type} [MeasurableSpace P]

/-- `f` is the sign indicator (≈ 0, +1, or -1), `e` is its control energy.
`c` is a lower bound on the safe-set measure. `near_zero` bounds a quadratic penalty for
deviations far from the sign set in the following simplified form:
if `f` is small, then `f² ≤ C * e`. -/
structure GoodBlock (μ : Measure P) (slice : (P → ℝ) → (P → ℝ) → Prop) (C c : ℝ)
    (f e : P × P → ℝ) : Prop where
  measurable_f : Measurable f
  measurable_e : Measurable e
  bound : PairBound f e
  near_zero : ∀ᵐ x ∂μ.prod μ, |f x| ≤ 1/2 → f x ^ 2 ≤ C * e x
  fst : ∀ᵐ y ∂μ, slice (fun x => f (x,y)) (fun x => e (x,y))
  snd : ∃ s : Set P, MeasurableSet s ∧ c ≤ μ.real s ∧
    ∀ᵐ x ∂μ.restrict s, slice (fun y => f (x,y)) (fun y => e (x,y))

/-- Each half of a seam. `ρ` is the short scale; one expects the energy << `ρ`. The parameter
`t` runs through (0,ρ); `γ(z,t)` is its location in the corresponding block. No assumptions on
the maps at `t=0`; use traces `w` instead. -/
structure GoodSide (μ : Measure P) (C ρ : ℝ) (f e : P × P → ℝ)
    {Z : Type} [MeasurableSpace Z] (ν : Measure Z) (γ : Z × ℝ → P × P) (w : Z → ℝ) :
    Prop where
  measurableOn : AEMeasurable γ (ν.prod (volume.restrict (Ioo 0 ρ)))
  mass : (ν.prod (volume.restrict (Ioo 0 ρ))).map γ ≤ ENNReal.ofReal C • μ.prod μ
  good : ∀ᵐ z ∂ν, Tendsto (fun t => f (γ (z,t))) (𝓝[>] 0) (𝓝 (w z)) ∧
    ∀ t ∈ Ioo 0 ρ, DifferentiableAt ℝ (fun t => f (γ (z,t))) t ∧
      (ρ * deriv (fun t => f (γ (z,t))) t)^2 ≤ C * e (γ (z,t))

/-- Endpoint signs. -/
def GoodBridge (μ : Measure P) (C ρ : ℝ) (f e g d : P × P → ℝ) (s : ℝ) : Prop :=
  ∃ (Z : Type) (_ : MeasurableSpace Z) (ν : Measure Z)
    (γ γ' : Z × ℝ → P × P) (w : Z → ℝ),
    IsProbabilityMeasure ν ∧ GoodSide μ C ρ f e ν γ w ∧
      GoodSide μ C ρ g d ν γ' (fun z => s * w z)

/-- Conclusion template: with sufficiently small energy per short scale, control the signal
by energy (so force regular-orbit label almost everywhere as energy tends to zero). -/
def SignEstimate (μ : Measure P) (slice : (P → ℝ) → (P → ℝ) → Prop) (C c : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (ρ : ℝ), 0 < ρ → ∀ f e g d : P × P → ℝ,
    GoodBlock μ slice C c f e → GoodBlock μ slice C c g d →
    GoodBridge μ C ρ f e g d 1 → GoodBridge μ C ρ f e g d (-1) →
    ∀ E : ℝ, ((∫ z, e z ∂μ.prod μ) + ∫ z, d z ∂μ.prod μ) ≤ E → K * E ≤ ρ →
      ((∫ z, f z ^ 2 ∂μ.prod μ) + ∫ z, g z ^ 2 ∂μ.prod μ) ≤ K * E

end Yamabe.Localization.Propagation

end

end

end OAI

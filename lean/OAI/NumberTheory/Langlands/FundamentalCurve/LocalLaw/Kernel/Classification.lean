module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.RadialAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Output

/-!
# Finite state and contact laws together

P2 localu: the contact law uses exactly the lift change in the adjusted
state model. `Solid` also says how to recover the fields interpretation
and determination up to gauge in Prop. fc:localu:state-f.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {G : Type} [Group G] [TopologicalSpace G]

/-- Slice normalizations and single-edge recovery at all positive prices.
Hence even if one pair is omitted from a list with ≥3 vertices,
one gets the assignment up to simultaneous left multiplication. -/
structure Solid (K : Kernel D G) : Prop where
  totals {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (x y : G) :
    ∀ t ∈ Set.range (time : D → ℝ),
      K.S p r x y (slice t) = ENNReal.ofReal (period D * min p (Real.exp t * r))
  relative {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (x y x' y' : G) :
    K.S p r x y = K.S p r x' y' → x⁻¹ * y = x'⁻¹ * y'

variable [IsTopologicalGroup G] [CompactSpace G]

/-- Package using the unadjusted and adjusted lifts `q` and `q'`.
`σ` realizes G as an SU2 quotient. -/
structure Classification (E : Experiments D) (K : Kernel D G)
    (q : D →ₜ* G) (c : ℝ → G) (d : UDual G → ℝ)
    (q' : D →ₜ* G) (σ : SU2 →ₜ* G) : Prop where
  presents : K.Presents E
  lift : K.FiniteLift q
  phase : Phase c
  radial : (K.twist c).Radial d
  new_presents : (K.twist c).Presents E
  new_lift : (K.twist c).FiniteLift q'
  new_lift_eq (a) : q' a = c (time a) * q a
  solid : (K.twist c).Solid
  sliceLaw : SliceLaw σ q'

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel

module

public import OAI.NumberTheory.ShaAV.AV.Basic
public import OAI.NumberTheory.ShaAV.Metric.Size

/-!
# Coefficients of the pole hyperplane

Used to divide all section values in the packet transfers. Fixed across
all sites and levels in an arena, with avoidance properties there imposed
separately. The exact evaluation `1` at zero and the geometrically uniform
bound suffice for the growth estimates.
-/

@[expose] public section
noncomputable section

namespace SAV.MX

open OAI.NumberTheory.RankCircuits EC

/-- The data required of coefficients `b` independently of the sites. -/
structure Pole (X : AV) (K : OAI.NumberTheory.ShaFiniteness.Amb) (b : X.ι → ℂ) : Prop where
  mem : ∀ i, b i ∈ K
  zero : b ⬝ᵥ X.coord 0 = 1
  bound (w : World) (i) : w.v (b i) ≤ w.loss (2 * Fintype.card X.ι) * X.size w 0

end SAV.MX

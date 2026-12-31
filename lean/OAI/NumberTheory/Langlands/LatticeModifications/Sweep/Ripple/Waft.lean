module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Ripple

/-!
# A perturbed weight
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Peak Filter Topology

namespace Ripple

/-- Any datum lifts through nearby weights, for weights in the zone S. -/
def Wafts {E : Type*} [TopologicalSpace E] (f : E → Ripple) (w : E) (S : Set E) : Prop :=
  ∀ ⦃a b z⦄, f w a b z → ∃ h : E → ℂ, h w = z ∧ ContinuousWithinAt h S w ∧
    ∀ v ∈ S, f v a b (h v)

def Rises (f : Ripple) (D : ℕ) (z : ℂ) : Prop :=
  ∀ (c : ℚ) (π : ℂ →ₗ[ℝ] ℝ),
    Spire D (π z) (fun a b => ∃ v, f a (c*a) v ∧ π v = b)

end Ripple

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep

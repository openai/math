module

public import OAI.NumberTheory.Langlands.LatticeModifications.CapsuleBook

/-!
# Finite witnesses for secants

This interface keeps the witness (not just its cost) for applications
involving budgets, masks or estimates on non-fixed site sets.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Capsule
open Filter
set_option autoImplicit false
variable {I : Type*} {U : UFrame I} [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {sites : I → Type*} (c : Capsule C sites)

/-- Affordable array, with cost increment at least y. -/
def Witness (v : Viewport U) (s : Set (Σ i, sites i)) (a b y : ℝ) :=
  ∃ K : ℝ, ∀ᶠ i in U.f, ∃ l : Finset (sites i),
    (∀ x ∈ l, ⟨i,x⟩ ∈ s) ∧ l.card * c.mass i ≤ K * c.unit i ∧
      y * (v.width i * c.unit i) ≤
        gap (l.sup fun x => c.item v i x b) (l.sup fun x => c.item v i x a)

end OAI.NumberTheory.Langlands.LatticeModifications.Capsule


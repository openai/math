module

public import Mathlib.RepresentationTheory.Basic
public import OAI.NumberTheory.Langlands.HilbRepDefs

/-!
# Forgetful map to algebraic representations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

variable {G : Type*} [Group G] [TopologicalSpace G] (π : HilbRep G)

/-- Underlying representation, forgetting continuity. -/
def rep : Representation ℂ G π :=
  ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp π.ρ

lemma rep_apply (g : G) (x : π) : π.rep g x = π.ρ g x := rfl

end OAI.NumberTheory.Langlands.HilbRep

module

public import OAI.Yamabe.Sobolev.MixedDef
public import OAI.Yamabe.Manifolds.Bundle.VectorBundle

namespace OAI

@[expose] public section

open Yamabe.Sobolev

namespace Yamabe.Manifolds.Bundle

variable {P X E : Type*}
  [TopologicalSpace P] [Space P]
  [TopologicalSpace X] [Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mixed regularity of a family of sections, in a frame of the target vector bundle. -/
def MixedSectionWithin (b : VectorBundle X E) (n : ℕ∞) (m : ℕ) (f : P → X → E) (s : Set P)
    (p : P) (x : X) : Prop :=
  MixedRegularityWithin n m (fun q y => (b.frame x y).symm (f q y)) s p x

abbrev MixedSection (b : VectorBundle X E) n m (f : P → X → E) := b.MixedSectionWithin n m f Set.univ

attribute [jet_goal f 2] MixedSectionWithin
attribute [jet_abbrev] MixedSection

end Yamabe.Manifolds.Bundle

end

end OAI

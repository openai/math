module

public import OAI.Yamabe.Monopole.CentralizerCoordinates

namespace OAI

/-!
# Boundary groups in a flag comparison
-/

set_option autoImplicit false

@[expose] public section
open Topology
open Yamabe.Manifolds Yamabe.Monopole

namespace Yamabe.TorusCap

/-- On the larger exterior group G, a boundary restriction into a product
of centralizers/torus; on the smaller H it factors through the torus.
We ask for the square to be a pullback, and the boundary restriction on
G an infinitesimal submersion. -/
structure FlagSide
    {G H : Type}
    [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
    {s : Finset (Fin 3)}
    (πb : G →G CentralizerGroup s) (inc : H →G G) (τ : H →G CentralizerGroup ∅) : Prop where
  embedding : IsEmbedding inc
  range_inc (g : G) :
    g ∈ Set.range inc ↔ πb g ∈ Set.range (CentralizerGroup.incl (Finset.empty_subset s))
  surjective : Function.Surjective πb.dLie
  comm (h : H) : CentralizerGroup.incl (Finset.empty_subset s) (τ h) = πb (inc h)

end Yamabe.TorusCap

end

end OAI

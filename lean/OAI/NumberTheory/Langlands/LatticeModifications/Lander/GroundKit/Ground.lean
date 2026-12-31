module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Civil
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Run

/-!
# Grounding a run via civil windows
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Lander
open Costume

class GroundKit : Prop where
  ground {I : Type} {K : Ac.{0}} [Tensor K] {E : Costumer K} {T : Theme I}
    {a : Run E T} :
    (∀ i, (a.actor i).Staffed) → (∀ i, (a.win i).Civil) → a.Open → a.Ground

end Lander
end OAI.NumberTheory.Langlands.LatticeModifications

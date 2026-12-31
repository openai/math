module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Climate
public import OAI.NumberTheory.Langlands.LatticeModifications.TicketLaw

/-!
# Winter schedule law
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG


open PIT Supply

class Winter : Prop where
  snow :
    ∀ {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    [Serre.Available.{0}] {x : Emission.Years K T} {U : UFrame I} {p s d F m},
    x.Age U p s d F m → Hinged (x.garden U F m) (x.viewer m) →
    ReadsRaw (Graph.Rep.row ((x.scene U F m).gen .direct) (0 : Idle)) (x.matrix U F m) →
    ∀ (A : Face), A ⊆ F → A.slots = F.slots →
    ∀ ζ z, ζ ∈ A.cone.tube → (x.venue U .direct F m).P.Redeems (A.route F ζ) z →
    Climate (x.matrix U F m) A ((x.venue U .direct F m).P.price z) (cost s ζ)

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

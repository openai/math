module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.OnePrice
public import OAI.NumberTheory.Langlands.LatticeModifications.TicketLaw

/-! Year scene one-price binding on the generating quiver. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years

open PIT Supply DG Shuttle

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  [Serre.Available.{0}] [TicketLaw] [RoofLaw]
  {x : Years K T} {U : UFrame I}

theorem Age.bonded {p s d F m} (h : x.Age U p s d F m)
    {z} (t : z ∈ F.cone.tube) (c : ((x.venue U .direct F m).P.price z).DirectComplete) :
    ((x.venue U .direct F m).P.price z).Bonded ((x.scene U F m).gen .direct) := by
  refine (h.gift.bonded t c).widen ?_
  rintro ⟨v,b⟩
  exact ⟨v, Prod.ext rfl (Subsingleton.elim (α := Idle) _ _)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years

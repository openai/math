module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.Under
public import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Plot

/-! # Decks under a fixed nonempty plot shape -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Travel.Plot

open Supply

lemma Layout.under {I : Type} {U : UFrame I} {F : Face} {N : Type*}
    {Z : Plot U N F} {d : Deck U} (h : Z.Layout d) (hf : F.Nonempty) :
    d.Under F :=
  ⟨h.valid, h.nonempty, fun _ ha => (h.shape _ ha).symm ▸ hf, fun _ ha => (h.shape _ ha).subset⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Travel.Plot

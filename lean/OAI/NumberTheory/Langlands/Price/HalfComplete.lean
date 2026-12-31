module

public import OAI.NumberTheory.Langlands.CompleteDef

/-! # One-sided completeness -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Filter Topology

variable {C : TriCat.{0}} (P : Price C)

/-- Every direct summit has an apex approached with vanishing errors. -/
def DirectComplete : Prop :=
  ∀ ⦃X f⦄, P.DirectSummit X f →
    ∃ (Y : C) (g : ∀ i, X i ⟶ Y),
      (∀ i, f i ≫ g (i+1) = g i) ∧ Tendsto (fun i => P.cost (g i)) atTop (𝓝 0)

/-- Every inverse summit has an apex approached with vanishing errors. -/
def InverseComplete : Prop :=
  ∀ ⦃X f⦄, P.InverseSummit X f →
    ∃ (Y : C) (g : ∀ i, Y ⟶ X i),
      (∀ i, g (i+1) ≫ f i = g i) ∧ Tendsto (fun i => P.cost (g i)) atTop (𝓝 0)

variable {P}

theorem Complete.directComplete (h : P.Complete) : P.DirectComplete := h.direct

theorem Complete.inverseComplete (h : P.Complete) : P.InverseComplete := h.inverse

end OAI.NumberTheory.Langlands.Price

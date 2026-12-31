module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Sibling
public import OAI.NumberTheory.Langlands.LatticeModifications.Eden

/-! # Cutting back seeds -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port

open _root_.CategoryTheory DG Emission PIT Supply

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Port K T)


variable (q : Aglet I → Prop)

/-- Seeds retained by a patch criterion. -/
abbrev trim : Graph :=
  ⟨{i : P.V // q i.val.ag},fun i j => P.Edge i.val j.val⟩

abbrev trimMap : Graph.Map (P.trim q) P.seed := ⟨Subtype.val,fun e => e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port


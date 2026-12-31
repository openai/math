module

public import OAI.NumberTheory.Langlands.WireSys.LabelSub
public import OAI.NumberTheory.Langlands.WireSys.Act

/-!
# Regular labels

A G-valued label on a wire of positive mass, with cells in an acted-on
subsystem, such that acting by g sends the cell of D to the cell of Dg.
In the compact case the law then has to be Haar (not needed for the definition).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

variable {C : Ac} [Tensor C] {S : WireSys C}
variable {G : Type*} [Group G] [MeasurableSpace G] {X : C}

/-- The label is regular for the given action. -/
structure RegularLabel (a : S.SubRightAct G) (m : S.Label X G) : Prop where
  pos : 0 < S.mass X
  hasLabel : a.sub.HasLabel m
  eval_cell (g : G) (D : Set G) : a.eval g (m.cell D) = m.cell ((· * g⁻¹) ⁻¹' D)

end OAI.NumberTheory.Langlands.WireSys.SubRightAct

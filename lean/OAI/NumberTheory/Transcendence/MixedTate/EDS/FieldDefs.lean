module

public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Defs
public import OAI.NumberTheory.Transcendence.MixedTate.OneField
public import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Index

/-!
# Numerical EDS completeness over larger fields
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.EDS

open Curves

/-- F₁ case of `cor:mzv-shuffle`. -/
def OverOne : Prop := Specialized F1

/-- Field adjoining D′ (nontrivial primitive character values) to F₁. -/
abbrev dirichletField :=
  IntermediateField.adjoin F1 (Set.range (fun i : DLIndex.Nontriv => i.val.val))

/-- Extension noted after the Dirichlet theorem. -/
def OverDirichlet : Prop := Specialized dirichletField

end OAI.NumberTheory.Transcendence.MixedTate.EDS

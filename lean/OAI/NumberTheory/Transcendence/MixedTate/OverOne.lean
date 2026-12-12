module

public import OAI.NumberTheory.Transcendence.MixedTate.OneField
public import OAI.NumberTheory.Transcendence.MixedTate.MZVCurve
public import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Over

/-! Assembly nodes for the MZV and Dirichlet L-value theorems. -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MixedTate

def MZVOverOne : Prop := MZVOver F1

def DirichletOverOne : Prop := DirichletOver F1

def DirichletCurve : Prop := ∀ i : DLIndex, i.val ∈ Curves.periodField

end OAI.NumberTheory.Transcendence.MixedTate

module

public import OAI.NumberTheory.Langlands.Param
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLCDefs
public import OAI.NumberTheory.Langlands.HilbDual.BZIrr
public import OAI.NumberTheory.Langlands.ParamFamily.Defs
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.IsobarDefs

/-! Local parameters of an isobar via the local correspondences directly. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def AutoFamily.params (π : AutoFamily F n) : ParamFamily.Actual F where
  dim := n
  finite v := _root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.localRec (π v).toIrr
  infinite v := (π v).archParam

abbrev UCusp.params (π : UCusp F n) := π.loc.params

namespace GlobalLanglandsGroup.Isobar

def params (I : Isobar F) : ParamFamily.Actual F where
  dim := I.rank
  finite v := (I.map fun p ↦ p.cusp.params.finite v).sum
  infinite v := (I.map fun p ↦ p.cusp.params.infinite v).sum

@[simp] lemma params_dim (I : Isobar F) : I.params.dim = I.rank := rfl

@[simp] lemma params_of [NeZero n] (π : UCusp F n) : (of π).params = π.params := by
  ext <;> simp [params, of] <;> rfl

end GlobalLanglandsGroup.Isobar
end OAI.NumberTheory.Langlands

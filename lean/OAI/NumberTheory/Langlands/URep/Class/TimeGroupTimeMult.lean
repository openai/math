module

public import OAI.Analysis.Langlands.Char
public import OAI.NumberTheory.Langlands.CompactURep

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.URep.Class

open Analysis.Langlands

variable {K : Type*} [Group K] [TopologicalSpace K]

/-- Multiplicity of the positive-sign time character, trivial on `K`. -/
def timeMult (X : URep.Class (TimeGroup K)) (t : ℝ) : ℕ :=
  (FRep.line ((timeChar t).comp (.fst _ _)).toMonoidHom).homDim X.rep

end OAI.NumberTheory.Langlands.URep.Class

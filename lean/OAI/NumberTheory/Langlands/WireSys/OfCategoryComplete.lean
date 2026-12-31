module

public import OAI.NumberTheory.Langlands.WireSys.OfCategory
public import OAI.CategoryTheory.Langlands.OfCategoryComplete

/-! Completeness on generic cuts. -/

public section

namespace OAI.NumberTheory.Langlands.WireSys

variable {C : Ac} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]

instance [LengthComplete C] : (ofCategory C).Complete :=
  inferInstanceAs (RankPP.ofCategory C).Complete

end OAI.NumberTheory.Langlands.WireSys

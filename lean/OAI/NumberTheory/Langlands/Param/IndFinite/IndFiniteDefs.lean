module

public import OAI.NumberTheory.Langlands.Param.AugArtin
public import OAI.NumberTheory.Langlands.Param.IndDefs

/-!
# Condition on finite parameter groups to compare global Euler data
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Param

variable (K L : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
variable {W W' : Type*}
  [Group W] [TopologicalSpace W] [WeilDegree W] [UpperRam W]
  [Group W'] [TopologicalSpace W'] [WeilDegree W'] [UpperRam W']

/-- An embedding compatible with degree and augmented Artin conductor. -/
structure IndFinite (i : W' →ₜ* W) : Prop extends GoodInd i where
  compatible : WeilDegree.Compatible i.toMonoidHom
  augArtin (P : Param (W' × SU2)) :
    (P.ind (i.prodMap (.id SU2))).augArtin K = P.augArtin L

end OAI.NumberTheory.Langlands.Param

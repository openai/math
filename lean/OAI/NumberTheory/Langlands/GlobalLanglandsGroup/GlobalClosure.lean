module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Globalization.Global
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Limit
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Bridge.GlobalBridge
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CharClosure
import OAI.NumberTheory.Langlands.CuspClosure
import OAI.NumberTheory.Langlands.ReductionClosure
import OAI.RepresentationTheory.Langlands.FlathClosure
import OAI.RepresentationTheory.Langlands.NonarchAdmissibilityClosure
import OAI.NumberTheory.Langlands.BZ.BasicTheoryClosure
import OAI.RepresentationTheory.Langlands.SCusp.CuspExistClosure
import OAI.LieTheory.Langlands.HaarClosure

/-!
Closures for pu:globalization and limit multiplicity.
-/

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open LieTheory.Langlands RepresentationTheory.Langlands

variable (F : Type) [Field F] [NumberField F]

attribute [local instance]
  haveCuspDecomp hasFiniteVolume
  hasFlath hasNonarchAdmissibility
  BZ.basicTheory SCusp.cuspExist haveUnipotentDHaar

/-- P6 pu:globalization and corollaries. -/
public theorem globalization : Globalization F := by
  exact Bridge.globalization (characterExtension F)

public theorem limitMult : LimitMult := by
  exact Bridge.limitMult

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup

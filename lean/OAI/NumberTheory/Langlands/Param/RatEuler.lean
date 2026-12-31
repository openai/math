module

public import OAI.NumberTheory.Langlands.Param.Family
public import OAI.NumberTheory.Langlands.LocalWeil.UpperRam
public import OAI.NumberTheory.Langlands.ParamFamily.Euler

/-!
# Euler data for compact parameters
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Param

open GlobalLanglandsGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

/-- Compact parameter, as a rational-field parameter independent of time. -/
def asRat (P : Param K) : Param (ZF K (.id ℚ)) :=
  (P.comp (ContinuousMonoidHom.snd ..)).comp (ZF.subtype ..)

/-- Euler data after trivial time-extension. -/
def ratEuler [HasLoc K] (P : Param K) : EulerData ℚ :=
  P.asRat.locFamily.euler

end OAI.NumberTheory.Langlands.Param

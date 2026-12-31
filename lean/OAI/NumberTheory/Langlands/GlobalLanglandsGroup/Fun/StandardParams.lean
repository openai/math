module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Analytic
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Weak
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Twist
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Genuine
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSM1.SM1
public import OAI.NumberTheory.Langlands.LocalLaws

import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Ze.Standard
import OAI.NumberTheory.Langlands.EulerBridge
import OAI.NumberTheory.Langlands.Param.FamilyOps

/-! Inputs for analytic induction. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun

structure StandardParams (F : Type) [Field F] [NumberField F] : Prop where
  dim (A : Isobar F) : A.params.CompatibleDim
  almost (A : Isobar F) : A.params.AlmostUnramified
  euler (A : Isobar F) : A.standardData = A.params.euler
  continuation (A : Isobar F) : A.standardData.HasContinuation
  fe (A : Isobar F) : A.standardData.HasFE A.standardEps

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [FullLocal K] [FullLocalBasic K] [GenuineWeil K] [FullLocalRam K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  [HasPicard K] [HasCoeff K] [WeakCorr K] [TwistCorr K] [ParamCorr K] [LocSM1 K]

theorem standardParams (h : Ze K ι) : StandardParams F where
  dim A := by rw [ParamCorr.params K ι]; exact Param.locFamily_compatibleDim _
  almost A := by rw [ParamCorr.params K ι]; exact LocSM1.unram (A.globalParam K ι)
  euler A := by
    rw [(h.standard A).euler, ParamCorr.params K ι]
    exact Param.fullEuler_eq_locFamily _
  continuation A := (h.standard A).continuation
  fe A := (h.standard A).fe

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun

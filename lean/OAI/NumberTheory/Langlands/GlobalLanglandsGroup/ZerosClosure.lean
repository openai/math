module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuClosure
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Zeros
import OAI.NumberTheory.Langlands.RS.ClosureTemperedPoles
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ZProof.ZerosProof
import OAI.NumberTheory.Langlands.Param.EulerOps
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.EulerData.AnalyticClosure
import OAI.NumberTheory.Langlands.EulerData.Eta
import OAI.NumberTheory.Langlands.ParamFamilyClosure
import OAI.NumberTheory.Langlands.RS.StrongFE

public section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [PrimeDistribution K] [FullLocal K] [FullLocalLaws K]
  [HasPicard K] [Picard K] [FullLocalPicard K]
  [_root_.OAI.NumberTheory.Langlands.HeckeLFunctions.HasSpectra K] [_root_.OAI.NumberTheory.Langlands.HeckeLFunctions.EulerBounds K] [HasCoeff K]
  [WeakCorr K] [TwistCorr K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

/-- P6 ze:main, ze:isobars, ze:determinant. -/
theorem ze : Ze K ι := by
  have : ParamFamily.EulerTheory := ParamFamily.eulerTheory
  have : RS.StrongFE F := RS.haveStrongFE F
  have hc : EulerData.SpectralAnalyticTheorem := EulerData.spectralAnalytic
  have hd : EulerData.DeterminantEtaTheorem := EulerData.determinantEta
  have : Pu K := PuResult.full (puResult K)
  refine ZProof.zeros K ι ⟨?_, ?_⟩ hc hd
  · rw [URep.Class.euler, URep.Class.toParam_zero, Param.fullEuler_zero]
  · intro x y
    rw [URep.Class.euler, URep.Class.toParam_add, Param.fullEuler_add]

include K ι in
/-- P6 pu:poles. -/
theorem rsTheorem : RS.Theorem F := by
  have := RS.haveStrongFE F
  have := RS.haveTemperedPoles F
  have : Pu K := PuResult.full (puResult K)
  have r := (Pu.ok (K := K) ι).ramanujan
  exact ⟨fun p q ↦ RS.StrongFE.law p q (r _ le_top p) (r _ le_top q),
    fun p q ↦ RS.TemperedPoles.poles p q (r _ le_top p) (r _ le_top q)⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup

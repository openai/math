module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignmentSpectrum
public import OAI.NumberTheory.Langlands.RunAPI
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension

import OAI.NumberTheory.Langlands.TowerAssembly
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Coherence
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.HeightClosureTowerSetup
import OAI.NumberTheory.Langlands.FundamentalCurve.ActionAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWaveClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveMotionSpectrum.MotionSpectrum

/-! Closure: HaveHeightSpectrum. -/

open OAI.NumberTheory.Langlands.FundamentalCurve

attribute [local instance]
  heightAPI
  haveWave
  HaveMotionSpectrum.proved

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ED

public theorem HaveHeightSpectrum.proved
    [Division] [Division.Laws] [PencilExtension.{0}] [AttainmentAPI] :
    HaveHeightSpectrum := by
  constructor
  intro B _ _ T _
  exact T.heightSetup_proved.coherentHeight.spectrum

end OAI.NumberTheory.Langlands.FundamentalCurve

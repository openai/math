module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Playbill
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveHave
import OAI.NumberTheory.Langlands.FundamentalCurve.AlignmentTypes
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion
import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Voiced

/-!
# Detection on harmonic sections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Standard _root_.CategoryTheory Shape

variable {B : Base} [B.R.NeutralTensor]
variable (T : Tower B) [SecondCountableTopology T.K]
  [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
  [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]

variable [B.Valid] [T.Valid]

open Standard.Canvas Forms ED
open scoped CanvasCast

variable [Division] [HaveHeightSpectrum] [HaveWave]

theorem loud_sound : Resounds (C := T.canvas) (sound T.hearsFull) where
  toPhrasing := phrasing _
  joint := joint _
  detects := by
    change Detects (K := T.K) (fun g => T.harmonic.pull (1,g))
    refine Voiced.detects _ fun X h => ?_
    obtain ⟨i,_,f,a,b⟩ := Wave.Realizes.detect T.heightRep X h.unitary
    refine ⟨i,f,fun i g v => ?_,b⟩
    rw [a]
    simp [Harmonic.pull]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

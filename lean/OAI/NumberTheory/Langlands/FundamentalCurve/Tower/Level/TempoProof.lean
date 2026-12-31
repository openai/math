module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Tempo
public import OAI.NumberTheory.Langlands.ED.LocalAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveHave
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalParadeLiftAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.AgreementProof
import OAI.NumberTheory.Langlands.FundamentalCurve.AlignmentTypes
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Cantus
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Rhythm

/-!
# Obtaining Tempo via renewal and saturation
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections ED Renewal

variable [Division] [HaveMotionSpectrum] [HaveHeightSpectrum]
variable [Division.Laws] [PencilExtension.{0}]
variable [SaturationAPI] [StageAPI] [ParadeAPI] [ParadeLiftAPI] [FixedAPI] [SkewAPI] [HaveWave]

public theorem metronome {B : Base} [B.R.NeutralTensor] [B.Valid] (T : Tower B) [T.Valid]
    (o : ∀ q : LieQuotient T.K, (lie q).Outlook)
    (c : B.R.Compatible) (e : ∃ Λ, B.R.EC Λ) :
    Metronome T where
  plays {q _ _ _} s := by
    have := o q
    have := (lie q).nontrivial
    have v := Outlook.ambient_valid (L := lie q)
    have f := FixedAPI.claims e s v
    have a := TapeAgreement.of_spectrum s v e ((Valid.level q).motionSpectrum true)
    exact ⟨_, Clef.dense (Wave.decomp (lie q).heightRep) (lie q).unitary_heightRep,
      fun v => ⟨_,inferInstance,hasCantus c f v⟩, fun k => hasRhythm s v a f k⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

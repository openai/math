module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.BlockPurity
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Partial
import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.Estimate
import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.Generation
import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.Binary
import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.Finite

/-!
# Joint character and symmetric moments: closure modulo upstream inputs

See `AwayFinal` for assembly.
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Joint

attribute [local instance] blockPurity compactGeneration finiteInputs

variable [PeriodRings] [LocalWDData] [LocalWDTheory]
  [AwayTheorem] [GoodPrimeTheorem]

theorem normalization [LAG.CompactAPI] : JointNormalization :=
  prove_jointNormalization

variable [GeoAPI]

theorem basics : SymmetricBasics :=
  prove_symmetricBasics

theorem estimate [LAG.CompactAPI] [TwistedPrimeTheorem] : JointEstimate := by
  let : GradedInput .two :=
    ⟨fun ι w hs hg hw => TwistedPrimeTheorem.geo ι w hg hs.semisimple hw⟩
  intro _ _ _ _ _ _ _ ι
  exact prove_jointEstimate .two ι

theorem estimatePoly [LAG.CompactAPI] (h : Frequency.NumberFieldConclusion) :
    JointEstimatePoly := by
  let : FrequencyAssumption := ⟨h⟩
  let := polyInput
  intro _ _ _ _ _ _ _ ι
  exact prove_jointEstimate .poly ι

theorem moment (h : Frequency.NumberFieldConclusion) : SymmetricMoment := by
  let : FrequencyAssumption := ⟨h⟩
  intro _ _ _ _ _ ι
  exact prove_symmetricMoment ι

end OAI.NumberTheory.Langlands.WeightMonodromy.Joint

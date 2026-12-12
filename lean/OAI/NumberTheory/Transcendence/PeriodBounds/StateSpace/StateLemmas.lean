module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws

/-!
# Bundling pad facts
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

namespace StateSpace

theorem ActionFacts.of_prerequisites [ActLaw] [ActBlockLaw] [ModerateLaw] [IntegerLaw] [RunLaw]
    [RateLaw] [IdentityLaw] : ActionFacts := by
  constructor
  all_goals assumption

theorem ComparatorFacts.of_prerequisites [ComparatorLaw] [ComparatorRateLaw] [SectionLaw] :
    ComparatorFacts := by
  constructor
  all_goals assumption

theorem ComplexFacts.of_prerequisites [LabelLaw] [LabelBlockLaw] [LabelModerateLaw] [WireLaw]
    [WireBlockLaw] [WireModerateLaw] [ContragredientLaw] [RealifyLaw] : ComplexFacts := by
  constructor
  all_goals assumption

theorem CoreFacts.of_prerequisites [CoreLaw] [CloseLaw] [LengthLaw] [UniformLengthLaw] [TailLaw]
    [UniformTailLaw] [BaryLaw] : CoreFacts := by
  constructor
  all_goals assumption

theorem DefectFacts.of_prerequisites [DefectLaw] [DefectOpLaw] [DefectCutLaw] [DefectPileLaw]
    [DefectActionLaw] : DefectFacts := by
  constructor
  all_goals assumption

theorem DialFacts.of_prerequisites [DialLaw] [SignLaw] [DialCloseLaw] : DialFacts := by
  constructor
  all_goals assumption

theorem FeeFacts.of_prerequisites [FeeLaw] : FeeFacts := by
  constructor
  all_goals assumption

theorem FlagFacts.of_prerequisites [FlagLaw] : FlagFacts := by
  constructor
  all_goals assumption

theorem FoldFacts.of_prerequisites [FoldLaw] [SpinLaw] : FoldFacts := by
  constructor
  all_goals assumption

theorem MaxwellConstruction.of_prerequisites [PrefixProjectionLaw] [PrefixBoundLaw] [MaxwellRealLaw] [MaxwellRealBound] [MaxwellComplexLaw]
    [MaxwellComplexBound] [MarkerLaw] [MarkerBoundLaw] : MaxwellConstruction := by
  constructor
  all_goals assumption

theorem GradeFacts.of_prerequisites [GradeLaw] [CGradeLaw] : GradeFacts := by
  constructor
  all_goals assumption

theorem MaxwellFacts.of_prerequisites [RMaxwellLaw] [RMaxwellTensorLaw] [RMaxwellActLaw]
    [MaxwellLaw] [MaxwellTensorLaw] [MaxwellActLaw] [MaxwellBridgeLaw] : MaxwellFacts := by
  constructor
  all_goals assumption

theorem RebaseFacts.of_prerequisites [RebaseLaw] : RebaseFacts := by
  constructor
  all_goals assumption

theorem SliceFacts.of_prerequisites [SliceLaw] [SliceRateLaw] : SliceFacts := by
  constructor
  all_goals assumption

theorem SpeedFacts.of_prerequisites [MaxwellDialLaw] [RMaxwellSpeedLaw] [MaxwellSpeedLaw] :
    SpeedFacts := by
  constructor
  all_goals assumption

theorem TailEstimateFacts.of_prerequisites [TailEstimateLaw] : TailEstimateFacts := by
  constructor
  all_goals assumption

theorem TensorFacts.of_prerequisites [ExtLaw] [ReindexLaw] [TensorLaw] [PileLaw] : TensorFacts := by
  constructor
  all_goals assumption

theorem HeatFacts.of_prerequisites [HeatLaw] : HeatFacts := by
  constructor
  all_goals assumption

theorem WarmFacts.of_prerequisites [HeatFacts] [WarmLaw] [WarmBoundLaw] : WarmFacts := by
  constructor
  all_goals assumption

end StateSpace

namespace AmbientSpace

theorem AmbientFacts.of_prerequisites [AmbientLaw] [StepLaw] [TensorLaw] : AmbientFacts := by
  constructor
  all_goals assumption

theorem FoldBaseFacts.of_prerequisites [FoldBaseLaw] [FoldCapsLaw] : FoldBaseFacts := by
  constructor
  all_goals assumption

theorem GradeBaseFacts.of_prerequisites [GradeBaseLaw] : GradeBaseFacts := by
  constructor
  all_goals assumption

theorem SeparateFacts.of_prerequisites [SeparateLaw] : SeparateFacts := by
  constructor
  all_goals assumption

end AmbientSpace

namespace DigitBand

theorem CropFacts.of_prerequisites [CropLaw] [TailLaw] [DiameterLaw] [TailBoundLaw] : CropFacts := by
  constructor
  all_goals assumption

end DigitBand

theorem StateLaws.of_prerequisites [StateSpace.ActionFacts] [AmbientSpace.AmbientFacts] [StateSpace.ComparatorFacts]
    [StateSpace.ComplexFacts] [StateSpace.CoreFacts] [DigitBand.CropFacts] [StateSpace.DefectFacts] [StateSpace.DialFacts]
    [StateSpace.FeeFacts] [DigitBand.FiniteTailFacts] [StateSpace.FlagFacts] [StateSpace.FoldFacts]
    [AmbientSpace.FoldBaseFacts] [StateSpace.MaxwellConstruction] [StateSpace.GradeFacts] [AmbientSpace.GradeBaseFacts]
    [StateSpace.MaxwellFacts] [StateSpace.RebaseFacts] [AmbientSpace.SeparateFacts] [StateSpace.SliceFacts]
    [StateSpace.SpeedFacts] [StateSpace.TailEstimateFacts] [StateSpace.TensorFacts] [StateSpace.WarmFacts] : StateLaws := by
  constructor
  all_goals assumption

end OAI.NumberTheory.Transcendence.PeriodBounds

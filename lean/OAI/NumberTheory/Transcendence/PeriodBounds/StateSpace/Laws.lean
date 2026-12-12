module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Separate
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Ambient
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Comparator
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Complex
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Core
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Crop
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Defect
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Dial
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Fee
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.FiniteTail
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Flag
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Fold
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.FoldBase
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.PrefixProjection
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Grade
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.GradeBase
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Maxwell
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Rebase
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Slice
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Speed
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Tail
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Tensor
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.BandReadings

/-!
# Collection of pad laws

All statement-side, over definitions in this directory.
The smaller subimports may suffice instead.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

class StateLaws : Prop where
  actionFacts : StateSpace.ActionFacts
  ambientFacts : AmbientSpace.AmbientFacts
  comparatorFacts : StateSpace.ComparatorFacts
  complexFacts : StateSpace.ComplexFacts
  coreFacts : StateSpace.CoreFacts
  cropFacts : DigitBand.CropFacts
  defectFacts : StateSpace.DefectFacts
  dialFacts : StateSpace.DialFacts
  feeFacts : StateSpace.FeeFacts
  finiteTailFacts : DigitBand.FiniteTailFacts
  flagFacts : StateSpace.FlagFacts
  foldFacts : StateSpace.FoldFacts
  foldBaseFacts : AmbientSpace.FoldBaseFacts
  maxwellConstruction : StateSpace.MaxwellConstruction
  gradeFacts : StateSpace.GradeFacts
  gradeBaseFacts : AmbientSpace.GradeBaseFacts
  maxwellFacts : StateSpace.MaxwellFacts
  rebaseFacts : StateSpace.RebaseFacts
  separateFacts : AmbientSpace.SeparateFacts
  sliceFacts : StateSpace.SliceFacts
  speedFacts : StateSpace.SpeedFacts
  tailEstimateFacts : StateSpace.TailEstimateFacts
  tensorFacts : StateSpace.TensorFacts
  warmFacts : StateSpace.WarmFacts

attribute [instance] StateLaws.actionFacts
attribute [instance] StateLaws.ambientFacts
attribute [instance] StateLaws.comparatorFacts
attribute [instance] StateLaws.complexFacts
attribute [instance] StateLaws.coreFacts
attribute [instance] StateLaws.cropFacts
attribute [instance] StateLaws.defectFacts
attribute [instance] StateLaws.dialFacts
attribute [instance] StateLaws.feeFacts
attribute [instance] StateLaws.finiteTailFacts
attribute [instance] StateLaws.flagFacts
attribute [instance] StateLaws.foldFacts
attribute [instance] StateLaws.foldBaseFacts
attribute [instance] StateLaws.maxwellConstruction
attribute [instance] StateLaws.gradeFacts
attribute [instance] StateLaws.gradeBaseFacts
attribute [instance] StateLaws.maxwellFacts
attribute [instance] StateLaws.rebaseFacts
attribute [instance] StateLaws.separateFacts
attribute [instance] StateLaws.sliceFacts
attribute [instance] StateLaws.speedFacts
attribute [instance] StateLaws.tailEstimateFacts
attribute [instance] StateLaws.tensorFacts
attribute [instance] StateLaws.warmFacts

end OAI.NumberTheory.Transcendence.PeriodBounds

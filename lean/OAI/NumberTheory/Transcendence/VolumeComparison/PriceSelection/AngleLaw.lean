module

public import OAI.Analysis.Harmonic.CircleMeasure
public import Mathlib.Probability.ProductMeasure

/-!
# Angle law for a countable pool of variables

*p-adic Schanuel* §8: independent dials, one for transport and one for private phases.
Use the earlier Circle Places probability convention.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection

open MeasureTheory
open scoped OAI.Analysis.Harmonic

/-- Places probability on complex circle. Open scoped
`OAI.Analysis.Harmonic` for measurability instances. -/
abbrev circleLaw : Measure Circle := OAI.Analysis.Harmonic.circleMeasure

/-- Countably many (transport or private) phase coordinates. -/
abbrev Dial := ℕ → Circle

/-- Independent Places phases. -/
def dialLaw : Measure Dial := Measure.infinitePi (fun _ ↦ circleLaw)

instance : IsProbabilityMeasure dialLaw := by
  unfold dialLaw
  infer_instance

/-- Tag (true=private), coordinate. -/
abbrev Slot := Bool × ℕ

def select (θ ω : Dial) (slot : Slot) : Circle :=
  (if slot.1 then ω else θ) slot.2

end OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection

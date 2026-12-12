module

public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Basic

/-! Purity in arbitrary-width groups. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Obj

open scoped unitInterval

variable {ι : Type*} [Digit] [Arena.Facts] {B : Batch ι} {X : ι → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]

/-- Purity: defect against anchors agrees with the chord.
As distinct from saturation in squared distance (cf.
IteratedPeriods.SaturatedRegisterBand). -/
structure PureOn (l u : ℝ) (x : Obj B X) : Prop where
  band : Band l u x
  profile (t : I) :
    D x (anchor B X ((1 - t : ℝ) * l + (t : ℝ) * u)) =
    algebraMap ℝ (Ht B.U) (1 - t : ℝ) * D x (anchor B X l)

end OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Obj

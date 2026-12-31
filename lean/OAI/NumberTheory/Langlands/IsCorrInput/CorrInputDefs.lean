module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace OAI.NumberTheory.Langlands

open MeasureTheory

/-- A compact bounded function on ℝ with Lipschitz translates in the L¹ norm
(e.g. a compactly supported BV function; arbitrary bounded modifications on null sets
within a compactum are allowed). Two such functions may be correlated to get a
Weil test. -/
structure IsCorrInput {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) : Prop where
  hasCompactSupport : HasCompactSupport f
  aestronglyMeasurable : AEStronglyMeasurable f
  bounded : ∃ B > 0, ∀ x, ‖f x‖ ≤ B
  shift : ∃ B > 0, ∀ t, ∫ x, ‖f (x+t) - f x‖ ≤ B * |t|

end OAI.NumberTheory.Langlands

module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.VisibilityBounds

/-! # Attaining the doubled optimum
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

open StateSpace

section
variable [Digit]

variable {α : Type} (l : Filter α) (k : α → ℝ) {A : α → Arena} [∀ i, (A i).Fold]
    (m : ∀ i, Meter (A i)) (t : Therm)

/-- Optima on the pair plane. -/
structure PlaneOptimumEstimates : Prop where
  plus_minus {v} (h : ControlledSeed l k m t plusQ v) :
    Optimum l k m t plusQ (fun i => (complexMaxwell t (v i)).rho) ∧
    Optimum l k m t minusQ (fun i => (complexMaxwell t (v i)).conj.rho)
  joint {v} (h : ControlledSeed l k m t reQ v) :
    let a := fun i => (glow t (v i)).toComplex.rho
    (∀ i n, Lower t.l (a i n)) ∧
      radialPass l k m t a (fun _ _ => plusQ) ∧
      radialPass l k m t a (fun _ _ => minusQ) ∧
      Tendsto (fun p =>
        dist (a p.1 p.2) ((radial p.2).step (A p.1) t 0) ^ 2 / Real.log (k p.1))
        (full l) (𝓝 (2 * t.width ^ 2))

end

/-- To go with the general cost theorem. To test both conjugate queries
test each real coordinate, so must pay together for two (by that theorem). -/
structure PlaneOptimumLaws : Prop where
  split [Digit] {α β : Type} {l : Filter α} {k : α → ℝ}
    {A : α → Arena} [∀ i, (A i).FlagInterpolation] [∀ i, (A i).Fold] {m : ∀ i, Meter (A i)}
    (grows : Tendsto k l atTop)
    (law : ∀ᶠ i in l, ∃ toll, (m i).Laws (k i) toll)
    {u : ℝ} (key : α → β) {B : α → DigitBand Duo} (x : ∀ i, A i (Labels (B i))) :
    let ok := fun q => Pass l k key m u x (fun _ => ask q)
    ok plusQ ∧ ok minusQ ↔ ∀ j, ok (coordQ j)
  replies [Digit] {α : Type} {l : Filter α} {k : α → ℝ}
    {A : α → Arena} [∀ i, (A i).FlagInterpolation] [∀ i, (A i).Fold] {m : ∀ i, Meter (A i)}
    (s : AsymptoticMeasurements l k m) (t : Therm) : PlaneOptimumEstimates l k m t
  depths [Digit] {α : Type} {l : Filter α} {k : α → ℝ} (grows : Tendsto k l atTop) :
    ∃ d : α → ℕ, Like l k (fun i => (Digit.val:ℝ)^d i)

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison

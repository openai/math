module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.VisibilityBounds

/-! # Seeds at logarithmic cost exist
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

/-- The seed construction. Uniform errors across systems. -/
class Beacons : Prop where
  obtains [Digit] {ι : Type} [Fintype ι]
    (t : Therm) (q : Query ι) :
    ∃ (C : (ℝ → ℝ) → ℝ) (b : (ℝ → ℝ) → ℝ → ℝ),
    ∀ (A : Arena) [A.FlagInterpolation] [A.Fold] (k : ℝ) (_ : 1 ≤ k),
      ∃ v : DepthState A ι k,
        ∀ (m : Meter A) (toll : ℝ → ℝ), m.Laws k toll →
          Kindle m t k q v (C toll) (b toll)

variable [Beacons] [Digit]

lemma Beacons.soak {ι : Type} [Fintype ι] {α : Type}
    (A : α → Arena) [∀ i, (A i).FlagInterpolation] [∀ i, (A i).Fold]
    (k : α → ℝ) (large : ∀ i, 1 ≤ k i) (t : Therm) (q : Query ι) :
    ∃ v : ∀ i, DepthState (A i) ι (k i),
      ∀ {l m}, AsymptoticMeasurements l k m → ControlledSeed l k m t q v := by
  obtain ⟨C, _, h⟩ := Beacons.obtains t q
  choose v hv using fun i => h (A i) (k i) (large i)
  refine ⟨v, ?_⟩
  rintro l m ⟨_, toll, laws⟩
  have good i := (hv i _ _ (laws i)).toSeed
  exact ⟨fun i => (good i).heats, _, .of_forall good⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison

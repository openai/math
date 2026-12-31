module

public import OAI.NumberTheory.Langlands.Tensor.EuclideanHeight

/-!
# From height to adelic laws — interface

P1 adelic calibration in Euclidean spaces; includes a general minimax
reformulation.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

variable {X K : Type} [Field K] [NumberField K]

/-- Simultaneous local prices for a *single* nonzero tensor; finitely
many distinct places in scope and one arbitrary scale per place.
This asks for plain prices, not measures. -/
def Price.SingleWitness [PseudoMetricSpace X] (H : Price X K) (s : Scope) : Prop :=
  ∀ {ι : Type} [Fintype ι] (v : ι → Place K), Function.Injective v → (∀ i, s.includes (v i)) →
    ∀ (c : ι → ℝ) (hc : ∀ i, 0 < c i),
      let τ := fun i => (v i).tariffAt (c i) (hc i)
      ∀ {α} [Finite α] (A : Format X α) (t : α → K), t ≠ 0 →
        ∃ q : ι → Price X K, (∀ i, (q i).Compares H (.id _) (τ i)) ∧
          ∑ i, (v i).weight * (q i).deficit H (.id _) (τ i) A t ≤ height t

/-- Minimax principle. -/
class SingleWitnessAPI : Prop where
  singleWitness_iff : ∀ {K} [Field K] [NumberField K]
    {X} [PseudoMetricSpace X] [Nonempty X] {H : Price X K},
    H.MetricLaw .trivial → ∀ {s}, H.SingleWitness s ↔ H.HasLaws s

alias Price.MetricLaw.singleWitness_iff := SingleWitnessAPI.singleWitness_iff

/-- Calibration of local laws from height. -/
class CalibrationAPI : Prop where
  hasLaws_of_height : ∀ {K} [Field K] [NumberField K]
    {X} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    {H : Price X K}, H.MetricLaw .trivial → H.Homogeneous → H.HeightBound → H.HasLaws .all

theorem euclideanBasic_of_height [CalibrationAPI] (h : EuclideanHeight) : EuclideanBasic := by
  intro X _ _ _ K _ _ _
  obtain ⟨H, hm, hh, hht⟩ := h K X
  exact ⟨H, hm, hh, CalibrationAPI.hasLaws_of_height hm hh hht⟩

end OAI.NumberTheory.Langlands.Tensor

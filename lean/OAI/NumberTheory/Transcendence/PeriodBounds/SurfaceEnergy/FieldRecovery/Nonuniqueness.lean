module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.OrbitCriterion
public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.AmplifiedSystem

/-!
# Orientation dependence and non-uniqueness

*Arithmetic estimates* §C.1 (hedge), in the actual amplified setting of §C.2.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal

open Circuit Presentation ThermalPrice Supply

/-- In every model at the step scale, there is a register where even
in the corresponding amplified space we have bona fide asymmetry
and a nonunique primitive. -/
def Rainbow : Prop :=
  ∃ _ : InterpolationSystem, ∀ {ι : Type} (b : ChargeScale ι) (B : ι → ℕ),
    (∀ i, 0 < B i) → (∀ i, b.step i = (√(B i : ℝ))⁻¹) → b.t = b.step →
    ∀ (s : ι → Side) (p : ∀ i, Thermal (b.t i)),
    ∃ A : Safe b.arch, (∀ i, Fintype.card (A i) = 2 ^ B i) ∧
    ∀ {S : Mask (Safe b.arch)} [Mask.Full S]
      (L : Nook (.arch b s p) S) (I : L.D → Type 1) [∀ d, Infinite (I d)],
      OrbitAsymmetry (Whole (.arch b s p) L I A)

open scoped ComplexConjugate in
lemma polar_charts (z : ℂ) :
    polar (Sail.land z) = Sail.land (conj z) ∧
      polar (Sail.sea z) = Sail.sea (conj z) := by
  refine ⟨rfl, ?_⟩
  by_cases h : z = 0
  · simp [h, polar]
  rw [Sail.sea_apply, Sail.sea_apply, Sail.invert_coe h, Sail.invert_coe (by simpa)]
  simp [polar]

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery

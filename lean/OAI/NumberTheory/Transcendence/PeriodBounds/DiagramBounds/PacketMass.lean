module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.PacketSelection
public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.EmbeddingLaws

/-! Mass of archimedean packets. -/

public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
open ExactCosts MeasureTheory Arith EmbeddingLaw

variable (K : Type) [Field K] [NumberField K]

lemma packet_mass_ratio (s : Set (K →+* ℂ)) :
    (sky K none).real s = s.ncard / (Module.finrank ℚ K : ℝ) := by
  classical
  change Set (K →+* completedAt none) at s
  change (sky K none).real s = s.ncard / (Module.finrank ℚ K : ℝ)
  lift s to Finset (K →+* completedAt none) using s.toFinite
  rw [Measure.real, ← sum_measure_singleton]
  rw [Finset.sum_congr rfl (fun σ _ => sky_singleton none σ)]
  simp [div_eq_mul_inv]

variable {K} {L : Type} [Field L] [NumberField L]

lemma packet_mass_after (f : K →+* L) (s : Set (K →+* ℂ)) :
    (sky L none).real {σ : L →+* ℂ | σ.comp f ∈ s} =
      s.ncard / (Module.finrank ℚ K : ℝ) := by
  rw [← packet_mass_ratio]
  change Set (K →+* completedAt none) at s
  exact (sky_pull none f).measureReal_preimage s.toFinite.measurableSet.nullMeasurableSet

lemma PacketField.mass {I : Type} {L : Leaf I} (d : PacketField L) (i : I) :
    L.δ ≤ (sky d.K none).real (d.packet i) := by
  let : NumberField L.D := {}
  exact (L.mass i).trans_eq (packet_mass_after (IntermediateField.inclusion d.le).toRingHom (L.P i)).symm

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

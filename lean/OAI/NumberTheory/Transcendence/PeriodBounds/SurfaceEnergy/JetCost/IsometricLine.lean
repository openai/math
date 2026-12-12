module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.DiskTargets
public import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.Inequality


namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open ExactCosts
open OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Presentation

private theorem thermal (h : FieldComparison.AdelicPriceExistence) {t : ℝ} (ht : 0 < t) :
    Nonempty (Thermal t) := by
  obtain ⟨R⟩ := h
  let σ : qbar →+* ℂ := qbar.val.toRingHom
  let μ := (R.sheet t ht).law none trivial σ
  have : MeasureTheory.IsProbabilityMeasure μ := ((R.sheet t ht).markov none trivial).isProbabilityMeasure σ
  obtain ⟨x,-⟩ := MeasureTheory.nonempty_of_measure_ne_zero (μ := μ)
    (s := Set.univ) (by simp)
  exact ⟨x⟩

public theorem IsometricLine.of_prerequisites : FieldComparison.AdelicPriceExistence → PureTargets.{1} → IsometricLine := by
  intro h _
  let m : Pace ℕ := ⟨Filter.hyperfilter ℕ, fun n => 1 / (n + 1), fun _ => by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop⟩
  exact brightLine (κ := ℕ)
    ⟨m, m.eps, fun i => (thermal h (m.eps_pos i)).some, fun _ => .east, fun _ => le_rfl⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost

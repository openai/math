module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Budget
public import OAI.NumberTheory.Transcendence.VolumeComparison.Clock

/-! # Comparison units at a tick -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open PeriodBounds

abbrev tickLevel {k : ℝ} (hk : 2 ≤ k) (n b : ℕ) : Level :=
  ⟨k, tick b, signal k n, hk, tick_pos b, tick_le_signal hk n b⟩

end OAI.NumberTheory.Transcendence.VolumeComparison

module

public import OAI.NumberTheory.Langlands.Probe.Model

/-!
# Horizontal location for phase tests
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

/-- The horizontal location for parameter `z` at offset `s`. -/
def spot {ι : Type} (z : ι → ℂ) (s : ℝ) : ι → ℝ :=
  fun i => -(z i).re - s * (z i).im

end OAI.NumberTheory.Langlands.Probe

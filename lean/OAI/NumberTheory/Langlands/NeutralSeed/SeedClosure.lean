module

public import OAI.NumberTheory.Langlands.FlagSeparation
public import OAI.NumberTheory.Langlands.NeutralSeed
import OAI.NumberTheory.Langlands.NeutralSeed.NeutralSeedBound

/-! Corollary: existence of a seed constant. -/

namespace OAI.NumberTheory.Langlands

public theorem NeutralSeed.hasSeed {A : Ac.{0}} [Abel A] [Measured A] [QLinear A]
    {c : ℝ} (hc : 0 < c) {d₀} (s : NeutralSeed A c d₀) : HasSeed A := by
  obtain ⟨B,h⟩ := NeutralSeed.toSeedBounded.{0} c hc d₀
  exact ⟨B,(h A s).seedAt⟩

end OAI.NumberTheory.Langlands

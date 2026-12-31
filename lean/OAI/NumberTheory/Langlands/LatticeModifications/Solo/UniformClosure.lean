module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Uniform
import OAI.NumberTheory.Langlands.Base.LevelSeed
import OAI.NumberTheory.Langlands.Transverse.BaseStrongOpAPI.StrongOpClosure

/-! Absolute seed flags at placements. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

public theorem exists_waveSeed : ∃ c, 0 < c ∧ ∃ d, WaveSeed c d := by
  have := Transverse.BaseStrongOpAPI.proved
  exact exists_waveSeed_of Base.seed_both

end OAI.NumberTheory.Langlands.LatticeModifications.Solo

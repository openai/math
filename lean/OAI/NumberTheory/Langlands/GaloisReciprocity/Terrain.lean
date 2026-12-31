module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic

/-!
# Parameters for inverse-transport stations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity


/-- Common parameters for working with stations. -/
structure Terrain where
  /-- Log-bandwidth. -/
  L : ℝ
  L_pos : 0 < L
  L_le : L ≤ 0.54
  /-- Good primes (places, tape laws and station joint pitch readings are taken here). -/
  good : Set Nat.Primes
  good_cofinite : goodᶜ.Finite
  /-- Period used for the strong language. -/
  N : ℕ
  N_pos : 0 < N

end OAI.NumberTheory.Langlands.GaloisReciprocity

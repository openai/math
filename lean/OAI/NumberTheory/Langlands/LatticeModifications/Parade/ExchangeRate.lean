module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quake
public import OAI.NumberTheory.Langlands.LatticeModifications.WordDim
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-! Rotation rate units. -/

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Parade
open FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  (p : Nat.Primes) (i : S.Leg)

/-- Settlement in price transport is exactly the factor in Roll. -/
theorem word_rate (q : S.QuakeShape) :
    (p : ℝ) ^ S.clock.dim (.inl i) =
      (((p : ℚ) ^ wordDim [q.step i] : ℚ) : ℝ) := by
  simp only [wordDim_cons, wordDim_nil, add_zero, Step.dim,
    q.rank_one, one_mul, Rat.cast_pow, Rat.cast_natCast]
  rfl

/-- And it's exactly destination v over source v in external
fixed-reference units. Destination k index smaller by one. -/
theorem reference_rate (t : S.Leg → ℝ) :
    S.clock.vol (t + Pi.single i (Real.log p)) =
      S.clock.vol t * (p : ℝ) ^ S.clock.dim (.inl i) := by
  rw [ClockData.vol_add]
  congr 1
  rw [ClockData.vol, Finset.prod_eq_single i]
  · rw [Pi.single_eq_same, Real.exp_log (by exact_mod_cast p.2.pos)]
  · intro j _ ne
    rw [Pi.single_eq_of_ne ne, Real.exp_zero, one_pow]
  · exact fun h => False.elim (h (Finset.mem_univ _))

end OAI.NumberTheory.Langlands.LatticeModifications.Parade

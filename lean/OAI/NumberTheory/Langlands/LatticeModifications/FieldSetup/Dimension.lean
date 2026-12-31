module
public import OAI.NumberTheory.Langlands.FieldSetup

/-!
Static dimension, e.g., for `Day.arrive`.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

theorem clock_totalDim_eq : S.clock.totalDim =
    Fintype.card S.Leg * (S.n - 1) + ∑ i, S.aux.dim i := by
  rw [ClockData.totalDim, Fintype.sum_sum_type]
  change ∑ _ : S.Leg, (S.n - 1) + ∑ i, S.aux.dim i = _
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

theorem clock_totalDim_pos [Nonempty S.Leg] : 0 < S.clock.totalDim := by
  rw [clock_totalDim_eq]
  have : 0 < S.n - 1 := Nat.sub_pos_of_lt S.hn
  exact Nat.add_pos_left (Nat.mul_pos Fintype.card_pos this) _

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

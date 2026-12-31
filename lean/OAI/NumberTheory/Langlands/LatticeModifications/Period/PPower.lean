module

public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Rel
public import OAI.NumberTheory.Langlands.Digit.PPower

/-!
# The relative quotient is primary
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Period

open Matrix

variable {p : ℕ} [Fact p.Prime]
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

open Filter Topology

instance (g b : GL ι ℚ_[p]) : Digit.PPower p (Rel g b) := by
  refine ⟨Eventually.exists (f := atTop) (eventually_all.mpr ?_)⟩
  intro y
  obtain ⟨x, rfl⟩ := digit_surjective y
  simp only [← map_nsmul, digit_eq_zero]
  have h : Tendsto (fun n : ℕ ↦ p ^ n • x.val) atTop (𝓝 0) := by
    simp only [← Nat.cast_smul_eq_nsmul ℚ_[p], Nat.cast_pow]
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (Padic.norm_p_lt_one (p := p))).smul_const x.val
  exact h ((isOpen_lat b).mem_nhds (zero_mem _))

end OAI.NumberTheory.Langlands.LatticeModifications.Period

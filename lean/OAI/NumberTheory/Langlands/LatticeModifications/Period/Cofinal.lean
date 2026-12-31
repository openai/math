module

public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Uniform
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Whole

/-! Uniform lattices give cofinal precision. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Period

open Filter

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Relative version of `Pulse.fine_le`. -/
theorem eventually_lat_uniform_pow (g b : GL ι ℚ_[p]) :
    ∀ᶠ n : ℕ in atTop, lat (uniform p ι ^ n * g) ≤ lat b := by
  simp only [lat_le_iff_whole, Whole, eventually_all]
  intro i j
  let c := (b⁻¹ * g).val i j
  have d : Tendsto (fun n : ℕ => ‖(p : ℚ_[p])‖ ^ n * ‖c‖) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (norm_nonneg _) (Padic.norm_p_lt_one (p := p))).mul_const ‖c‖
  filter_upwards [d.eventually (ge_mem_nhds zero_lt_one)] with n hn
  rw [← mul_assoc, ← ((uniform_commute b⁻¹).pow_left n).eq, mul_assoc, Units.val_mul,
    Units.val_pow_eq_pow_val, uniform_val, ← Nat.cast_pow, ← nsmul_eq_mul,
    Matrix.smul_apply, nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow]
  exact hn

end OAI.NumberTheory.Langlands.LatticeModifications.Period

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Local
import Mathlib.Analysis.Normed.Ring.Ultra

/-! Uniformizer scalar matrix. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Period

open Matrix

variable (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι]

def uniform : GL ι ℚ_[p] :=
  GeneralLinearGroup.scalar ι (Units.mk0 p (by
    exact_mod_cast (Fact.out : p.Prime).ne_zero))

lemma uniform_val : (uniform p ι).val = p := by
  change Matrix.scalar ι (p : ℚ_[p]) = _
  rw [map_natCast]

variable {p ι}

lemma uniform_commute (g : GL ι ℚ_[p]) : Commute (uniform p ι) g :=
  GeneralLinearGroup.scalar_commute _ _

lemma lat_uniform (g : GL ι ℚ_[p]) : lat (uniform p ι * g) ≤ lat g := by
  rw [(uniform_commute g).eq]
  intro v hv
  rw [mem_lat] at *
  let w := (lin (g * uniform p ι)).symm v
  have he : (lin g).symm v = p • w := by
    apply (lin g).injective
    rw [LinearEquiv.apply_symm_apply]
    nth_rw 1 [← (lin (g * uniform p ι)).apply_symm_apply v]
    change lin (g * uniform p ι) w = _
    rw [lin_apply, Units.val_mul, uniform_val, ← mulVec_mulVec]
    rw [natCast_mulVec, Nat.cast_smul_eq_nsmul, lin_apply]
  rw [he, ← Nat.cast_smul_eq_nsmul ℚ_[p], norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans hv

lemma lat_uniform_pow (g : GL ι ℚ_[p]) (n : ℕ) : lat (uniform p ι ^ n * g) ≤ lat g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (lat_uniform _).trans ih

lemma le_lat_uniform_pow (g : GL ι ℚ_[p]) (n : ℕ) : lat g ≤ lat ((uniform p ι ^ n)⁻¹ * g) := by
  simpa using lat_uniform_pow ((uniform p ι ^ n)⁻¹ * g) n

end OAI.NumberTheory.Langlands.LatticeModifications.Period

module

public import OAI.NumberTheory.Langlands.TiltOfCp
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm

/-!
The value groups over the completed algebraic closure.
-/

namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands

private lemma norm_spectral (K : Type*) [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] {L : Type*} [NormedField L] [Algebra K L] [NormSMulClass K L]
    [Algebra.IsAlgebraic K L] (x : L) : ‖x‖ = spectralNorm K L x := by
  refine @norm_apply_of_isAlgebraic K L L _ _ (spectralNorm.normedField K L)
    (inferInstance : Algebra K L) ?_ _ _ _ (AlgHom.id K L) x
    (Algebra.IsAlgebraic.isAlgebraic _)
  let := spectralNorm.normedField K L
  let := spectralNorm.normedAlgebra K L
  infer_instance

variable {p : ℕ} [Fact p.Prime]

public lemma alg_exists_depth_rat {L : Type*} [NormedField L] [Algebra ℚ_[p] L]
    [NormSMulClass ℚ_[p] L] [Algebra.IsAlgebraic ℚ_[p] L] {x : L} (hx : x ≠ 0) :
    ∃ q : ℚ, ‖x‖ = pRad p q := by
  let f := minpoly ℚ_[p] x
  have h : f.coeff 0 ≠ 0 :=
    minpoly.coeff_zero_ne_zero (Algebra.IsIntegral.isIntegral x) hx
  refine ⟨(f.coeff 0).valuation / (f.natDegree : ℚ), ?_⟩
  rw [norm_spectral ℚ_[p], spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow]
  change ‖f.coeff 0‖ ^ _ = _
  rw [Padic.norm_eq_zpow_neg_valuation h, ← Real.rpow_intCast,
    ← Real.rpow_mul (Nat.cast_nonneg p), pRad]
  push_cast
  congr 1
  ring

public lemma QpBar.exists_depth_rat {x : QpBar p} (hx : x ≠ 0) :
    ∃ q : ℚ, ‖x‖ = pRad p q :=
  alg_exists_depth_rat hx

public lemma Cp.exists_depth_rat {x : Cp p} (hx : x ≠ 0) :
    ∃ q : ℚ, ‖x‖ = pRad p q := by
  have h := norm_pos_iff.mpr hx
  obtain ⟨y, hy⟩ := (denseRange p).exists_dist_lt x h
  rw [dist_eq_norm, sub_eq_add_neg] at hy
  have e := IsUltrametricDist.norm_eq_of_add_norm_lt_max (hy.trans_le (le_max_left ..))
  rw [norm_neg, norm_algebraMap, norm_one, mul_one] at e
  rw [e] at h ⊢
  exact QpBar.exists_depth_rat (norm_pos_iff.mp h)

public lemma Tilt.exists_depth_rat {x : Tilt p (Cp p)} (hx : x ≠ 0) :
    ∃ q : ℚ, ‖x‖ = pRad p q := by
  have h := norm_pos_iff.mpr hx
  rw [← norm_sharp] at h ⊢
  exact Cp.exists_depth_rat (norm_pos_iff.mp h)

end OAI.NumberTheory.Langlands

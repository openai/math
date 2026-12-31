module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Gauges
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Langlands.Schatten.Dual
import OAI.NumberTheory.Langlands.SchattenFinite
import OAI.NumberTheory.Langlands.Schatten.Isometry
import OAI.NumberTheory.Langlands.UDual.Schur

/-!
# Trace norm compression from a Schur marginal

Paper 3 §28. To prove contraction under normalized trace norm (`fee_le`), test
on rank one xy*. Factor through any unit vector z and use HS×HS, with the two
squared HS norms computed via the normalized trace (`tr`, proved by Schur).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc

open _root_.MeasureTheory TimeGroup Schatten FundamentalCurve
open scoped NNReal ENNReal

open InnerProductSpace ContinuousLinearMap

variable {K : Type} [Group K] [TopologicalSpace K]
variable {ρ τ : UDual K}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma scalar_trace (F : Op ρ →L[ℂ] ℂ)
    (h : ∀ k A, F (compactOp ρ k ∘L A) = F (A ∘L compactOp ρ k)) :
    ∃ c, ∀ A, F A = c * trace A := by
  obtain ⟨S, hS⟩ := TC.dualEquiv.surjective (F ∘L TC.valL ..)
  have e (A) : F A = trace (S ∘L A) :=
    by simpa only [comp_apply, TC.dualEquiv_apply, TC.valL_apply, TC.val_ofFiniteDom] using
      (DFunLike.congr_fun hS (TC.ofFiniteDom _ _ _ A)).symm
  have hc k : S ∘L compactOp ρ k = compactOp ρ k ∘L S := by
    apply TC.dualEquiv.injective
    refine DFunLike.ext _ _ fun T => ?_
    rw [TC.dualEquiv_apply, TC.dualEquiv_apply, comp_assoc, ← e, h, e,
      ← comp_assoc, (isTraceClass_of_finite_dom _).trace_comp_comm, comp_assoc]
  obtain ⟨c,hc⟩ := ρ.simple.exists_smul_of_commutes S.toLinearMap
    (fun k => congrArg toLinearMap (hc k))
  have s : S = c • 1 := congrArg LinearMap.toContinuousLinearMap hc
  refine ⟨c,fun A => ?_⟩
  rw [e, s, smul_comp, show (1 : Op ρ) ∘L A = A from rfl,
    (isTraceClass_of_finite_dom _).trace_smul]
  rfl

lemma compact_inv_mul (ρ : UDual K) (k : K) :
    compactOp ρ k⁻¹ ∘L compactOp ρ k = 1 :=
  congrArg LinearMap.toContinuousLinearMap
    (show ρ.act k⁻¹ * ρ.act k = 1 by rw [← map_mul, inv_mul_cancel, map_one])

/-- Covariant compression of a matrix factor. -/
structure Margin (ρ : UDual K) (j : τ.Space →ₗᵢ[ℂ] E) where
  L : Op ρ →L[ℂ] (E →L[ℂ] E)
  id : L 1 = 1
  mul (A B) : L (A ∘L B) = L A ∘L L B
  star (A) : L A.adjoint = (L A).adjoint
  cov (k : K) (A B) : compactOp ρ k ∘L A = B ∘L compactOp ρ k →
    let J := j.toContinuousLinearMap
    compactOp τ k ∘L J.adjoint ∘L L A ∘L J =
      J.adjoint ∘L L B ∘L J ∘L compactOp τ k

private lemma tr_one : trace (1 : Op ρ) = ρ.dim := by
  rw [trace_eq]
  change LinearMap.trace ℂ ρ.Space 1 = _
  rw [LinearMap.trace_one]
  simp [UDual.Space, URep.Space]

namespace Margin

variable {j : τ.Space →ₗᵢ[ℂ] E} (m : Margin ρ j)

def comp : Op ρ →L[ℂ] Op τ :=
  compL _ _ _ _ j.toContinuousLinearMap.adjoint ∘L
    j.toContinuousLinearMap.precomp E ∘L m.L

lemma comp_eq (A) : m.comp A =
    j.toContinuousLinearMap.adjoint ∘L m.L A ∘L j.toContinuousLinearMap := rfl

lemma comp_one : m.comp 1 = 1 := by
  rw [comp_eq, m.id]
  exact adjoint_isometry_comp _

private lemma tr_inv k A :
    trace (m.comp (compactOp ρ k ∘L A)) =
      trace (m.comp (A ∘L compactOp ρ k)) := by
  let X := compactOp τ k
  let Y := compactOp τ k⁻¹
  let U := m.comp (compactOp ρ k ∘L A)
  let V := m.comp (A ∘L compactOp ρ k)
  have xy : X ∘L Y = 1 := by simpa using compact_inv_mul τ k⁻¹
  have yx : Y ∘L X = 1 := compact_inv_mul ..
  have e : X ∘L V = U ∘L X := (m.cov k _ _ (comp_assoc ..).symm).trans (by
    simp [U, X, comp_eq, ContinuousLinearMap.comp_assoc])
  calc
    trace U = trace (U ∘L X ∘L Y) := by rw [xy]; rfl
    _ = trace V := by
      rw [← ContinuousLinearMap.comp_assoc, ← e,
        (isTraceClass_of_finite_dom _).trace_comp_comm, ← ContinuousLinearMap.comp_assoc,
        yx]
      rfl

/-- Maximally mixed marginal. -/
lemma tr (A) : trace (m.comp A) = (τ.dim / ρ.dim : ℂ) * trace A := by
  let F := TC.trace ℂ _ ∘L (TC.ofFiniteDom _ _ _).toContinuousLinearMap ∘L m.comp
  have trf B : F B = trace (m.comp B) := by
    simpa [F] using (TC.trace_val (TC.ofFiniteDom _ _ _ (m.comp B))).symm
  obtain ⟨c, hc⟩ := scalar_trace F fun k B => by simpa [trf] using m.tr_inv k B
  have : (τ.dim / ρ.dim : ℂ) = c := by
    rw [div_eq_iff (by exact_mod_cast ρ.dim_pos.ne')]
    simpa [trf, comp_one, tr_one] using hc 1
  rw [← trf, hc, this]

private lemma hs_sq (A) :
    hsNorm (m.L A ∘L j.toContinuousLinearMap)^2 =
      (τ.dim / ρ.dim : ℝ) * hsNorm A ^ 2 := by
  have r := m.tr (A.adjoint ∘L A)
  rw [comp_eq, m.mul, m.star, (isHS_of_finite_dom _).trace_adjoint_comp_self] at r
  have e :
      (hsNorm (m.L A ∘L j.toContinuousLinearMap) : ℂ)^2 =
        (τ.dim / ρ.dim : ℂ) * (hsNorm A : ℂ)^2 := by
    refine ((isHS_of_finite_dom _).trace_adjoint_comp_self).symm.trans ?_
    rw [adjoint_comp]
    simpa only [ContinuousLinearMap.comp_assoc] using! r
  apply Complex.ofReal_injective
  push_cast
  exact e

private lemma comp_le (A B : Op ρ) :
    traceNorm (m.comp (A.adjoint ∘L B)) ≤
      (τ.dim / ρ.dim : ℝ) * (hsNorm A * hsNorm B) := by
  rw [comp_eq, m.mul, m.star, comp_assoc, ← comp_assoc, ← adjoint_comp]
  refine ((isHS_of_finite_cod _).traceNorm_comp_le (isHS_of_finite_dom _)).trans ?_
  rw [hsNorm_adjoint]
  have : 0 ≤ hsNorm A * hsNorm B := mul_nonneg (hsNorm_nonneg _) (hsNorm_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, m.hs_sq, m.hs_sq]
  exact le_of_eq (by ring)

private lemma rank_le (x y : ρ.Space) :
    traceNorm (m.comp (rankOne ℂ x y)) ≤
      (τ.dim / ρ.dim : ℝ) * (‖x‖ * ‖y‖) := by
  obtain ⟨z,hz⟩ : ∃ z : ρ.Space, ‖z‖ = 1 := by
    let i : Fin ρ.dim := ⟨0, ρ.dim_pos⟩
    exact ⟨EuclideanSpace.single i 1, by simp⟩
  simpa [hsNorm_rankOne, adjoint_rankOne, rankOne_comp_rankOne,
    inner_self_eq_norm_sq_to_K, hz] using m.comp_le (rankOne ℂ z x) (rankOne ℂ z y)

theorem trace_le (A) :
    traceNorm (m.comp A) ≤ (τ.dim / ρ.dim : ℝ) * traceNorm A := by
  let L := (TC.ofFiniteDom _ _ _).toContinuousLinearMap ∘L m.comp ∘L TC.valL _ _ _
  have n : ‖L‖ ≤ (τ.dim / ρ.dim : ℝ) := by
    refine TC.norm_clm_le L (by positivity) fun y x => ?_
    simpa only [L, comp_apply, TC.valL_apply, TC.val_rankOne, ContinuousLinearEquiv.coe_coe,
      TC.norm_ofFiniteDom] using m.rank_le y x
  simpa only [L, comp_apply, TC.valL_apply, TC.val_ofFiniteDom, ContinuousLinearEquiv.coe_coe,
    TC.norm_ofFiniteDom] using L.le_of_opNorm_le n (TC.ofFiniteDom _ _ _ A)

theorem fee_le (A) :
    eTraceNorm (m.comp A) / τ.dim ≤ eTraceNorm A / ρ.dim := by
  rw [ENNReal.div_le_iff (by simp [τ.dim_pos.ne']) (by simp)]
  have h := ENNReal.ofReal_le_ofReal (m.trace_le A)
  rw [(isTraceClass_of_finite_dom _).ofReal_traceNorm, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_div_of_pos (by exact_mod_cast ρ.dim_pos),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    (isTraceClass_of_finite_dom _).ofReal_traceNorm] at h
  simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h

end Margin

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc

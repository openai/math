module

public import OAI.Yamabe.Boundary.PoissonBlockRate
public import OAI.Yamabe.TorusCap.SpectralAnalysis.Physical

namespace OAI

/-!
# Normalization

Divide full boundary Hessian by scalar rate. The resulting bounded
operator is a compact perturbation of the normalized principal part,
hence squares to identity modulo compacts.
-/

namespace Yamabe.TorusCap.SpectralAnalysis
public noncomputable section

open Monopole Manifolds Sobolev OAI.Yamabe.Boundary Spectrum
open Gauge (gaugeOrder)
open TangentialTrace (SpectralComponent projection grad energyB)
open FullTrace (plus minus lowMode ofTan tan reflect)
open scoped RealInnerProductSpace Topology NormedInstances

set_option maxSynthPendingDepth 8

open Index

lemma block_up {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m) (x : Trace m E) (k) :
    Modes.block k ((muDrop m).symm x) = (mu k)⁻¹ • Modes.block k x := by
  have e (y : Trace (m+1) E) : Modes.block k (muDrop m y) = mu k • Modes.block k y := by
    apply CoefficientPair.ext <;> simp [coef_muDrop]
  specialize e ((muDrop m).symm x)
  rw [ContinuousLinearEquiv.apply_symm_apply] at e
  rw [e, inv_smul_smul₀ (mu_pos k).ne']

local notation:max "EndF" => FullTrace →L[ℝ] FullTrace

private lemma drop_lt :
    ((gaugeOrder+1 : ℕ) : ℝ) - 1/2 < ((gaugeOrder+1+1 : ℕ) : ℝ) - 1/2 := by
  push_cast; linarith

private def boost : EndF :=
  Modes.lower drop_lt.le ∘L (muDrop (gaugeOrder+1)).symm.toContinuousLinearMap

private lemma block_boost (k x) :
    Modes.block k (boost x) = (mu k)⁻¹ • Modes.block k x := by
  rw [boost, ContinuousLinearMap.comp_apply, Modes.block_lower]
  exact block_up ..

private lemma mod_boost : boost ≈ₖ 0 :=
  CompactDifference.zero_iff.mpr ((Modes.isCompactOperator_lower drop_lt).comp_clm _)

local notation:max "b₀" => (bhat BoundaryFiber.sym (gaugeOrder+1) : EndF)

private lemma block_principal (k x) :
    Modes.block k (b₀ x) =
      (mu k)⁻¹ • BoundaryFiber.hessianBlock 0 k (Modes.block k x) := by
  rw [block_bhat, BoundaryFiber.hessianBlock_origin, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, div_eq_inv_mul]

private lemma principal_sq : b₀ ^ 2 = 1 - boost * boost := by
  refine ContinuousLinearMap.ext fun x => Modes.ext_block fun k => ?_
  rw [pow_two, mul_apply_eq_comp, block_principal, block_principal, map_smul,
    BoundaryFiber.hessianBlock_sq_origin, smul_smul, smul_smul, sub_apply, one_apply_eq_self,
    mul_apply_eq_comp, map_sub, block_boost, block_boost, smul_smul]
  have hm := (mu_pos k).ne'
  have he : (mu k)⁻¹ * (mu k)⁻¹ * (mu k ^ 2 - 1) =
      1 - (mu k)⁻¹ * (mu k)⁻¹ := by
    field_simp
  rw [he, sub_smul, one_smul]

private def potential : TorusAngles →L[ℝ] EndF := Modes.mapL ∘L BoundaryFiber.potential

def Q (t : TorusAngles) : EndF := b₀ + boost * potential t

lemma mod_Q (t) : Q t ≈ₖ b₀ := calc
  _ ≈ₖ b₀ + (0 : EndF) * potential t := CompactDifference.add (.rfl _) (mod_mul mod_boost (.rfl _))
  _ = b₀ := by rw [zero_mul, add_zero]

lemma block_Q (t k x) :
    Modes.block k (Q t x) =
      (mu k)⁻¹ • BoundaryFiber.hessianBlock t k (Modes.block k x) := by
  have e := BoundaryFiber.hessianBlock_add 0 t k
  rw [zero_add] at e
  rw [Q, add_apply, mul_apply_eq_comp, map_add, block_principal, block_boost,
    potential, ContinuousLinearMap.comp_apply, Modes.mapL_apply, Modes.block_map,
    e, add_apply, smul_add]

lemma polar : Polar Modes.block BoundaryFiber.hessianBlock (fun k => (mu k)⁻¹) Q lowMode
    (fun t => plus t - minus t) where
  ext := Modes.ext_block
  sym := BoundaryFiber.hessianBlock_symm
  pos k := inv_pos.mpr (mu_pos k)
  sym_q t x y := by
    change ⟪Q t x, y⟫ = ⟪x, Q t y⟫
    exact ft_modes.inner_eq fun k => by
      rw [block_Q, block_Q, real_inner_smul_left, real_inner_smul_right,
        inner_move (BoundaryFiber.hessianBlock_symm t k)]
  sym_s t x y := inner_lowMode ..
  block_q := block_Q
  block_s := block_lowMode
  block_a t k x := by rw [sub_apply, map_sub, block_plus, block_minus]
  comm t r x := Modes.ext_block fun k => by
    rw [block_Q, block_lowMode, block_lowMode, block_Q, map_smul, (slab k).comm_S t r]
  sq t := calc
    _ ≈ₖ b₀ ^ 2 := mod_pow (mod_Q t) 2
    _ = _ := principal_sq
    _ ≈ₖ 1 - (0 : EndF) * 0 := CompactDifference.sub (.rfl _) (mod_mul mod_boost mod_boost)
    _ = 1 := by rw [zero_mul, sub_zero]
  analytic t :=
    (analyticAt_const (v := b₀)).add
      ((analyticAt_const (v := boost)).mul (potential.analyticAt t))

lemma finite_lowMode (t : TorusAngles) : FiniteDimensional ℝ (lowMode t).range :=
  polar.finite t

lemma sign_mod (t) : plus t - minus t ≈ₖ b₀ :=
  (polar.mod_a t).trans (mod_Q t)

lemma isCompact_bhat_plus (t : TorusAngles) :
    IsCompactOperator ((1 - bhat BoundaryFiber.sym (gaugeOrder+1) : FullTrace →L[ℝ] FullTrace) ∘L plus t) := by
  apply CompactDifference.zero_iff.mp
  calc
    _ ≈ₖ (1 - (plus t - minus t)) ∘L plus t :=
      (CompactDifference.sub (.rfl _) (sign_mod t).symm).pre _
    _ = 0 := ContinuousLinearMap.ext fun x => by simp [plus_plus, minus_plus]

lemma isCompact_bhat_minus (t : TorusAngles) :
    IsCompactOperator ((1 + bhat BoundaryFiber.sym (gaugeOrder+1) : FullTrace →L[ℝ] FullTrace) ∘L minus t) := by
  apply CompactDifference.zero_iff.mp
  calc
    _ ≈ₖ (1 + (plus t - minus t)) ∘L minus t :=
      (CompactDifference.add (.rfl _) (sign_mod t).symm).pre _
    _ = 0 := ContinuousLinearMap.ext fun x => by simp [plus_minus, minus_minus]

end
end Yamabe.TorusCap.SpectralAnalysis

end OAI

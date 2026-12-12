module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.J
public import OAI.NumberTheory.Transcendence.Modularity.CuspExpansion
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Upper
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Normalization of the modular invariant

The discriminant product gives the regular part of `j` in the cusp coordinate.
Its value at the cusp is 744. A weight-zero cusp form for the full modular group
vanishes, so holomorphic modularity and this normalization determine `j`.

The product and cusp-form proofs adapt idioms from Mathlib's Discriminant
and DedekindEta files.

Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck

Copyright (c) 2024 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, David Loeffler

This file was modified.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open UpperHalfPlane MixedTate.Elliptic Modularity ModularForm Filter Topology MatrixGroups

@[expose] public section

/-- Third ordinary derivative of the modular invariant in the upper half-plane coordinate. -/
def j''' (τ : ℍ) : ℂ := deriv (j'' ∘ ofComplex) τ

/-- A holomorphic function on the upper half-plane invariant under `SL(2, ℤ)`. -/
def IsHolomorphicModular (f : ℍ → ℂ) : Prop :=
  (∀ τ : ℍ, DifferentiableAt ℂ (f ∘ ofComplex) (τ : ℂ)) ∧
    (∀ (g : SL(2, ℤ)) τ, f (g • τ) = f τ)

/-- Modularity, Fourier expansion, uniqueness at the cusp, and derivative formulas for `j`. -/
structure ModularInvariantNormalization : Prop where
  modular : IsHolomorphicModular j
  expansion : ∃ c : ℕ → ℂ, ∀ τ : ℍ,
    HasSum (fun n => c n * cuspParameter τ ^ (n + 1)) (j τ - (cuspParameter τ)⁻¹ - 744)
  cusp : HasPrincipalPart j
  unique : ∀ f, IsHolomorphicModular f → HasPrincipalPart f → f = j
  deriv (τ : ℍ) :
    HasDerivAt (j ∘ ofComplex) (j' τ) (τ : ℂ) ∧
    HasDerivAt (j' ∘ ofComplex) (j'' τ) (τ : ℂ) ∧
    HasDerivAt (j'' ∘ ofComplex) (j''' τ) (τ : ℂ)

end

local notation "disc" => Metric.ball (0 : ℂ) 1

open Function.Periodic

private lemma cuspParameter_mem_ball (τ : ℍ) : cuspParameter τ ∈ disc :=
  mem_ball_zero_iff.mpr (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos)

private lemma cuspParameter_ne_zero (τ : ℍ) : cuspParameter τ ≠ 0 := Complex.exp_ne_zero _

private lemma tendsto_cuspParameter : Tendsto cuspParameter atImInfty (𝓝 0) := by
  exact qParam_tendsto_atImInfty one_pos

private lemma unitBall_mem_nhds : disc ∈ 𝓝 0 := Metric.ball_mem_nhds 0 one_pos

/-! ### Cusp coordinate -/

private def discriminantProduct (z : ℂ) : ℂ := ∏' n : ℕ, (1 - z ^ (n + 1))

private lemma differentiableOn_discriminantProduct : DifferentiableOn ℂ discriminantProduct disc :=
  differentiableOn_tprod_one_sub_pow

private lemma discriminantProduct_zero : discriminantProduct 0 = 1 := by simp [discriminantProduct]

private lemma discriminantProduct_ne_zero {z : ℂ} (hz : z ∈ disc) : discriminantProduct z ≠ 0 := by
  by_cases h : z = 0
  · rw [h, discriminantProduct_zero]
    exact one_ne_zero
  have hp := im_invQParam_pos_of_norm_lt_one one_pos (mem_ball_zero_iff.mp hz) h
  simpa only [discriminantProduct, eta_q, qParam_right_inv one_ne_zero h] using eta_tprod_ne_zero hp

private lemma discriminant_eq_cuspParameter_mul (τ : ℍ) : discriminant τ = cuspParameter τ * discriminantProduct (cuspParameter τ) ^ 24 := by
  rw [discriminant_eq_q_prod]
  congr 1
  rw [discriminantProduct, ← (multipliable_one_sub_pow (mem_ball_zero_iff.mp (cuspParameter_mem_ball τ))).tprod_pow]

private lemma hasDerivAt_discriminantProduct_zero : HasDerivAt discriminantProduct (-1) 0 := by
  suffices logDeriv discriminantProduct 0 = -1 by
    rw [logDeriv_apply, discriminantProduct_zero, div_one] at this
    rw [← this]
    exact (differentiableOn_discriminantProduct.differentiableAt unitBall_mem_nhds).hasDerivAt
  let f (n : ℕ) (z : ℂ) := 1 - z ^ (n + 1)
  have e (n : ℕ) : logDeriv (f n) 0 = if n = 0 then -1 else 0 := by
    rw [logDeriv_apply]
    have h := (hasDerivAt_pow (n + 1) (0 : ℂ)).const_sub 1
    change HasDerivAt (f n) _ _ at h
    rw [h.deriv]
    cases n <;> simp [f]
  have hsum : Summable (fun n => logDeriv (f n) 0) := by
    simp_rw [e]
    exact (hasSum_single 0 fun b hb => ite_eq_right hb).summable
  have h := logDeriv_tprod_eq_tsum Metric.isOpen_ball (mem_of_mem_nhds unitBall_mem_nhds)
    (f := f) (by simp [f]) (by unfold f; fun_prop) hsum
    multipliableLocallyUniformlyOn_one_sub_pow (discriminantProduct_ne_zero (mem_of_mem_nhds unitBall_mem_nhds))
  simpa [e] using! h

private def eisensteinSeriesFourAtCusp : ℂ → ℂ := cuspFunction 1 E₄

private lemma differentiableOn_eisensteinSeriesFourAtCusp : DifferentiableOn ℂ eisensteinSeriesFourAtCusp disc := fun _ hz =>
  (ModularFormClass.differentiableAt_cuspFunction E₄ one_pos one_mem_strictPeriods_SL
    (mem_ball_zero_iff.mp hz)).differentiableWithinAt

private lemma eisensteinSeriesFourAtCusp_param (τ : ℍ) : eisensteinSeriesFourAtCusp (cuspParameter τ) = E₄ τ := by
  exact SlashInvariantFormClass.eq_cuspFunction _ τ one_mem_strictPeriods_SL one_ne_zero

private lemma eisensteinSeriesFourAtCusp_zero : eisensteinSeriesFourAtCusp 0 = 1 := by
  have : (qExpansion 1 E₄).coeff 0 = 1 :=
    EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩
  simpa [eisensteinSeriesFourAtCusp, qExpansion_coeff] using this

private lemma hasDerivAt_eisensteinSeriesFourAtCusp_zero : HasDerivAt eisensteinSeriesFourAtCusp 240 0 := by
  have : deriv eisensteinSeriesFourAtCusp 0 = 240 := by
    simpa [eisensteinSeriesFourAtCusp, qExpansion_coeff] using E₄_qExpansion_coeff_one
  rw [← this]
  exact (differentiableOn_eisensteinSeriesFourAtCusp.differentiableAt unitBall_mem_nhds).hasDerivAt

private def cuspParameterMulJ (z : ℂ) : ℂ := eisensteinSeriesFourAtCusp z ^ 3 / discriminantProduct z ^ 24

private lemma differentiableOn_cuspParameterMulJ : DifferentiableOn ℂ cuspParameterMulJ disc :=
  (differentiableOn_eisensteinSeriesFourAtCusp.pow 3).div (differentiableOn_discriminantProduct.pow 24) fun _ hz => pow_ne_zero _ (discriminantProduct_ne_zero hz)

private lemma cuspParameterMulJ_zero : cuspParameterMulJ 0 = 1 := by simp [cuspParameterMulJ, discriminantProduct_zero, eisensteinSeriesFourAtCusp_zero]

private lemma hasDerivAt_cuspParameterMulJ_zero : HasDerivAt cuspParameterMulJ 744 0 := by
  have h := (hasDerivAt_eisensteinSeriesFourAtCusp_zero.pow 3).div (hasDerivAt_discriminantProduct_zero.pow 24) (by simp [discriminantProduct_zero])
  norm_num [eisensteinSeriesFourAtCusp_zero, discriminantProduct_zero] at h
  exact h

private def regularPart : ℂ → ℂ := dslope cuspParameterMulJ 0

private lemma differentiableOn_regularPart : DifferentiableOn ℂ regularPart disc :=
  (Complex.differentiableOn_dslope unitBall_mem_nhds).mpr differentiableOn_cuspParameterMulJ

private lemma regularPart_zero : regularPart 0 = 744 := by
  rw [regularPart, dslope_same, hasDerivAt_cuspParameterMulJ_zero.deriv]

private lemma regularPart_cuspParameter (τ : ℍ) : regularPart (cuspParameter τ) = j τ - (cuspParameter τ)⁻¹ := by
  rw [regularPart, dslope_of_ne _ (cuspParameter_ne_zero _), slope_def_field, sub_zero,
    cuspParameterMulJ_zero, cuspParameterMulJ, eisensteinSeriesFourAtCusp_param, j, discriminant_eq_cuspParameter_mul]
  ring

private lemma hasPrincipalPart_j : HasPrincipalPart j := by
  have h := (differentiableOn_regularPart.differentiableAt unitBall_mem_nhds).continuousAt.tendsto.comp tendsto_cuspParameter
  simpa only [HasPrincipalPart, Function.comp_def, regularPart_zero, regularPart_cuspParameter] using h

private def regularCoeff (n : ℕ) : ℂ := (n.factorial : ℂ)⁻¹ * iteratedDeriv n regularPart 0

private lemma hasSum_j_expansion (τ : ℍ) :
    HasSum (fun n => regularCoeff (n + 1) * cuspParameter τ ^ (n + 1)) (j τ - (cuspParameter τ)⁻¹ - 744) := by
  have h : HasSum (fun n => regularCoeff n * cuspParameter τ ^ n) (regularPart (cuspParameter τ)) := by
    simpa only [sub_zero, smul_eq_mul, regularCoeff, mul_assoc, mul_left_comm, mul_comm] using
      Complex.hasSum_taylorSeries_on_ball differentiableOn_regularPart (cuspParameter_mem_ball τ)
  have h0 : regularCoeff 0 = 744 := by simp [regularCoeff, regularPart_zero]
  simpa [h0, regularPart_cuspParameter] using (hasSum_nat_add_iff' 1).mpr h

/-! ### Uniqueness -/

open MatrixGroups

private lemma holomorphic_invariant_vanishing {f : ℍ → ℂ} (hf : IsHolomorphicModular f)
    (h : Tendsto f atImInfty (𝓝 0)) : f = 0 := by
  have hslash (g : SL(2, ℤ)) : f ∣[(0 : ℤ)] g = f := by
    funext τ
    rw [SL_slash_apply, hf.2, neg_zero, zpow_zero, mul_one]
  let F : CuspForm 𝒮ℒ 0 := {
    toFun := f
    slash_action_eq' := by
      rintro _ ⟨g, rfl⟩
      exact hslash g
    holo' := fun τ => mdifferentiableAt_iff.mpr (hf.1 τ)
    zero_at_cusps' := fun hc =>
      (OnePoint.isZeroAt_iff_forall_SL2Z hc).mpr fun g _ => by rw [hslash]; exact h
  }
  obtain ⟨a, ha⟩ := ModularFormClass.levelOne_weight_zero_const F
  change f = _ at ha
  rw [ha] at h ⊢
  have ha0 : a = 0 := tendsto_nhds_unique tendsto_const_nhds h
  rw [ha0]
  rfl

private lemma eq_of_hasPrincipalPart {f g : ℍ → ℂ} (hf : IsHolomorphicModular f) (hcf : HasPrincipalPart f)
    (hg : IsHolomorphicModular g) (hcg : HasPrincipalPart g) : f = g := by
  refine sub_eq_zero.mp (holomorphic_invariant_vanishing ⟨?_, ?_⟩ ?_)
  · exact fun τ => (hf.1 τ).sub (hg.1 τ)
  · intro u τ
    simp only [Pi.sub_apply, hf.2, hg.2]
  · unfold HasPrincipalPart at hcf hcg
    simpa only [sub_self, sub_sub_sub_cancel_right] using! hcf.sub hcg

/-! ### Derivatives and modularity from uniformization -/

private lemma analyticAt_upperHalfPlane_deriv {f : ℍ → ℂ} {τ : ℍ}
    (hf : AnalyticAt ℂ (f ∘ ofComplex) (τ : ℂ)) :
    AnalyticAt ℂ ((fun z : ℍ => deriv (f ∘ ofComplex) z) ∘ ofComplex) (τ : ℂ) := by
  refine hf.deriv.congr ?_
  filter_upwards [eventuallyEq_coe_comp_ofComplex τ.im_pos] with z hz
  exact congrArg (deriv (f ∘ ofComplex)) hz.symm

/-- The modular invariant satisfies its normalized Fourier expansion and derivative formulas. -/
public theorem modularInvariantNormalization : ModularInvariantNormalization := by
  have : JTheory := JTheory.assemblyStep
  have hm : IsHolomorphicModular j :=
    ⟨fun τ => mdifferentiableAt_iff.mp (JTheory.holomorphic τ),
      fun g _ => (JTheory.eq_iff.mpr ⟨g, rfl⟩).symm⟩
  refine ⟨hm, ⟨_, hasSum_j_expansion⟩, hasPrincipalPart_j, fun _ hf hcf => eq_of_hasPrincipalPart hf hcf hm hasPrincipalPart_j, ?_⟩
  intro τ
  have h := (UpperHalfPlane.mdifferentiable_iff.mp JTheory.holomorphic).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
  have h' : AnalyticAt ℂ (j' ∘ ofComplex) (τ : ℂ) := analyticAt_upperHalfPlane_deriv h
  have h'' : AnalyticAt ℂ (j'' ∘ ofComplex) (τ : ℂ) := analyticAt_upperHalfPlane_deriv h'
  exact ⟨h.differentiableAt.hasDerivAt, h'.differentiableAt.hasDerivAt,
    h''.differentiableAt.hasDerivAt⟩

end OAI.NumberTheory.Transcendence.IteratedPeriods

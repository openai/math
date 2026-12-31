module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Cost
import OAI.NumberTheory.Langlands.UDual.SchurEstimate
import OAI.NumberTheory.Langlands.UDual.FourierPoly
import OAI.GroupTheory.Langlands.FourierTrig
import OAI.NumberTheory.Langlands.Cyl
import OAI.NumberTheory.Langlands.URep.CylChar

/-!
# Operator trace, compact Fourier inversion and Schur averaging
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc

open GroupTheory.Langlands MeasureTheory.Langlands
open _root_.MeasureTheory TimeGroup Schatten FundamentalCurve
open scoped NNReal ENNReal

open scoped Analysis.Langlands.Frobenius ComplexConjugate

variable {K : Type} [Group K] [TopologicalSpace K] (ρ : UDual K) (t : ℝ)

public theorem good [IsTopologicalGroup K] [CompactSpace K] :
    Energy.Good (char ρ t) := by
  let X := (mode ρ t).urep
  apply char_good
  exact X.cylSmooth_char.postcomp
    (show ContDiff ℝ _ (fun y : ℂ => y / ρ.dim) by fun_prop)

public lemma xi_m x y : xi ρ t (x*y) = xi ρ t x ∘L xi ρ t y := by
  rw [xi,map_mul]
  rfl
public lemma xi_star x : (xi ρ t x).adjoint = xi ρ t x⁻¹ := by
  exact (matrixOp_conjTranspose ((mode ρ t).urep.ρ x)).symm.trans
    (congr_arg matrixOp ((mode ρ t).urep.ρ_inv x).symm)

public lemma xi_trace z : trace (xi ρ t z) = ρ.dim * char ρ t z := by
  have h : (ρ.dim : ℂ) ≠ 0 := by exact_mod_cast (dim_pos ρ).ne'
  rw [char, mul_div_cancel₀ _ h]
  exact trace_matrixOp _

private lemma square (g : Energy.Good (char ρ t)) z :
    hsNorm (gap ρ t z)^2 = 2 * (ρ.dim * (loss ρ t z : ℝ)) := by
  have s := (isHS_of_finite_dom (gap ρ t z)).trace_adjoint_comp_self
  have id : (gap ρ t z).adjoint ∘L gap ρ t z =
      (xi ρ t 1 - xi ρ t z) - (xi ρ t z⁻¹ - xi ρ t 1) := by
    simp only [gap, map_sub, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
      xi_star, ← xi_m]
    simp
  rw [id] at s
  have sub (A B : Op ρ) := (isTraceClass_of_finite_dom A).trace_sub (isTraceClass_of_finite_dom B)
  simp only [sub, xi_trace, g.one, g.inv] at s
  replace s := congr_arg Complex.re s
  simp [pow_two] at s
  rw [loss, Real.coe_toNNReal _ (sub_nonneg.mpr
    ((Complex.re_le_norm _).trans (g.norm_le z)))]
  linarith

public theorem tame [IsTopologicalGroup K] [CompactSpace K] :
    Tame ρ t := by
  have g := good ρ t
  refine ⟨fun z => TC.ofFiniteDom ℂ _ _ (gap ρ t z),
    fun z => TC.eTraceNorm_val (TC.ofFiniteDom ℂ _ _ (gap ρ t z)), ?_⟩
  constructor
  · exact (TC.ofFiniteDom ℂ _ _).continuous.comp
      ((continuous_xi _ _).sub continuous_const)
  · have := g.smooth.continuous
    unfold loss
    fun_prop
  · simp [gap]
  · simp [loss,g.one]
  · intro z
    rw [← NNReal.coe_le_coe]
    simp only [coe_nnnorm, TC.norm_ofFiniteDom, NNReal.coe_mul, NNReal.coe_natCast,
      NNReal.coe_ofNat]
    refine (traceNorm_le_finite_dom _).trans ?_
    rw [show Module.finrank ℂ ρ.Space = ρ.dim by
      simp [UDual.Space, URep.Space]]
    gcongr
    exact (norm_sub_le ..).trans (by linarith [norm_xi_le ρ t z, norm_xi_le ρ t 1])
  · intro z
    refine mul_le_mul_right ?_ _
    have b := (Complex.abs_re_le_norm _).trans (g.norm_le z)
    rw [loss, Real.toNNReal_le_iff_le_coe]
    norm_num
    linarith [(abs_le.mp b).1]
  · intro x y
    have e : gap ρ t x + gap ρ t y - gap ρ t (x*y) =
        -(gap ρ t x ∘L gap ρ t y) := by
      simp only [gap, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
        ← xi_m, one_mul, mul_one]
      abel
    rw [← map_add, ← map_sub, e, map_neg, nnnorm_neg, ← NNReal.coe_le_coe]
    simp only [coe_nnnorm, TC.norm_ofFiniteDom, NNReal.coe_add,
      NNReal.coe_mul, NNReal.coe_natCast]
    refine ((isHS_of_finite_dom _).traceNorm_comp_le (isHS_of_finite_dom _)).trans ?_
    linarith [square ρ t g x, square ρ t g y,
      sq_nonneg (hsNorm (gap ρ t x) - hsNorm (gap ρ t y))]

private def traceL : Op ρ →L[ℂ] ℂ :=
  (TC.trace ℂ _).comp (TC.ofFiniteDom ℂ _ _).toContinuousLinearMap

private def B : Op ρ →L[ℂ] Op ρ →L[ℂ] ℂ :=
  (ContinuousLinearMap.compL ℂ _ _ _ (traceL ρ)).comp
    (ContinuousLinearMap.compL ℂ _ _ _)

private lemma B_eq (H T) : B ρ H T = trace (H ∘L T) :=
  (TC.trace_val (TC.ofFiniteDom ℂ _ _ (H ∘L T))).symm

public def standardBracket : Bracket K where
  B := B
  bound ρ H T h := by
    rw [B_eq, ← ofReal_norm, ← (isTraceClass_of_finite_dom H).ofReal_traceNorm]
    apply ENNReal.ofReal_le_ofReal
    refine (isTraceClass_of_finite_dom _).norm_trace_le.trans
      (((isTraceClass_of_finite_dom _).traceNorm_comp_le T).trans ?_)
    exact mul_le_of_le_one_right (traceNorm_nonneg _) h

public lemma standardBracket_eq (H T) :
    standardBracket.B ρ H T = trace (H ∘L T) :=
  B_eq ρ H T

private lemma mat_k k : matrixOp (ρ.ρ k) = compactOp ρ k := by rfl

private lemma xi_k k : xi ρ t (1,k) = compactOp ρ k := by
  rw [xi_eq]
  simp [Energy.cis, Energy.x]

private lemma rotated k z :
    gap ρ t (rotate k z) =
    (compactOp ρ k ∘L gap ρ t z) ∘L compactOp ρ k⁻¹ := by
  simp only [← xi_k ρ t, gap, ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.sub_comp, ← xi_m, mul_one]
  rw [show ((1,k⁻¹) : TimeGroup K) = (1,k)⁻¹ by simp]
  rw [mul_inv_cancel]
  rfl

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

private lemma schurAux (H D : Op ρ) :
    (∫ k, ‖B ρ H ((compactOp ρ k ∘L D) ∘L compactOp ρ k⁻¹)‖ ∂haarProb K)
       ≤ traceNorm H * traceNorm D / ρ.dim := by
  obtain ⟨A,rfl⟩ := matrixOp.surjective H
  obtain ⟨D,rfl⟩ := matrixOp.surjective D
  have h := ρ.norm_trace_conj_le A D
  simp_rw [← trace_matrixOp, matrixOp_mul, mat_k] at h
  simp_rw [B_eq]
  exact h

private lemma schur : standardBracket.Schur (K := K) := by
  intro ρ t H z
  let f k := B ρ H (gap ρ t (rotate k z))
  have c : Continuous f := by
    have gc : Continuous (gap ρ t) := (continuous_xi ρ t).sub continuous_const
    have co : Continuous (fun k => rotate k z) := by unfold rotate; fun_prop
    exact (B ρ H).continuous.comp (gc.comp co)
  have h : (ρ.dim : ℝ) * (∫ k, ‖f k‖ ∂haarProb K)
      ≤ traceNorm (gap ρ t z) * traceNorm H := by
    rw [mul_comm, ← le_div_iff₀ (by exact_mod_cast dim_pos ρ), mul_comm _ (traceNorm H)]
    unfold f
    simp_rw [rotated]
    exact schurAux ..
  replace h := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    ofReal_integral_norm_eq_lintegral_enorm (integrable_haarProb_continuous c),
    ENNReal.ofReal_mul (traceNorm_nonneg _),
    (isTraceClass_of_finite_dom _).ofReal_traceNorm,
    (isTraceClass_of_finite_dom _).ofReal_traceNorm] at h
  exact h

private lemma proj (f : TimeGroup K → ℂ) (x : Multiplicative ℝ) k :
    ρ.dim * standardBracket.part f ρ (x,k) = ρ.proj (fun k => f (x,k)) k := by
  have e : matrixOp (ρ.fourier (fun k => f (x,k))) =
      pane (compactOp ρ) f x.toAdd := by
    rw [UDual.fourier, URep.fourier, ← ContinuousLinearEquiv.integral_comp_comm]
    simp only [map_smul, pane]
    rfl
  rw [UDual.proj, UDual.poly_apply, ← trace_matrixOp, matrixOp_mul, mat_k, e]
  exact congrArg _ (B_eq _ _ _)

private lemma projHasSum [T2Space K] (g : C(K, ℂ)) (c : UDual K → ℝ≥0∞)
    (hc : (∑' ρ, c ρ) < ∞)
    (h : ∀ ρ : UDual K, ∀ k, ‖ρ.proj g k‖ₑ ≤ c ρ) :
    HasSum (fun ρ : UDual K => ρ.proj g) g := by
  have hs : Summable (fun ρ : UDual K => ρ.proj g) := by
    refine (ENNReal.summable_toReal hc.ne).of_norm_bounded fun ρ => ?_
    rw [ContinuousMap.norm_le_of_nonempty]
    intro k
    rw [← ENNReal.ofReal_le_iff_le_toReal (ENNReal.ne_top_of_tsum_ne_top hc.ne ρ), ofReal_norm]
    exact h ρ k
  obtain ⟨p,hp⟩ := hs
  suffices p = g by subst p; exact hp
  refine ext_of_fourier fun ρ => ?_
  have hρ : HasSum (fun τ : UDual K => ρ.fourier (τ.proj g)) (ρ.fourier p) :=
    ρ.fourierCLM.hasSum hp
  rw [← ρ.fourier_proj g]
  exact hρ.unique (hasSum_single ρ fun τ ne => ρ.fourier_proj_ne ne.symm _)

public theorem standardBracket_complete [T2Space K] :
    standardBracket.Complete (K := K) := by
  rintro f hf c hc h ⟨x,k⟩
  let g : C(K,ℂ) := ⟨fun k => f (x,k), hf.1.comp (by fun_prop)⟩
  have hg := projHasSum g c hc fun ρ y => by
    have := h ρ (x,y)
    rw [proj] at this
    exact this
  simp_rw [proj]
  exact ContinuousMap.hasSum_apply hg k

public theorem bracket [T2Space K] :
    ∃ R : Bracket K, R.Schur ∧ R.Complete :=
  ⟨standardBracket, schur, standardBracket_complete⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc

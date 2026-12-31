module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Prime
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Witness
import OAI.NumberTheory.Langlands.PeterWeylDual
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Basic
import OAI.NumberTheory.Langlands.SchattenFinite
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Sampling.Band
import OAI.NumberTheory.Langlands.UDual.FourierPoly
import OAI.NumberTheory.Langlands.Schatten.Matrix
import Mathlib.Analysis.Fourier.Inversion

/-!
# Profiles and tiles

Paper 3 §28. A tile is a profile from a single compact irrep ρ:
`showTile ρ F` with time-varying matrix F. Its cost is the w'-weighted
trace norm in time frequency, **without** the usual dim factor since the
matrix of the compact Fourier transform is F/dim.

A profile of finite gauge is absolutely summable over compact types; use
this expansion twice to deduce `PairEstimate.mul` by triangle inequality
if we know the product estimate for single tiles.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc

/-! ## Reducing pointwise product to single compact types -/

section

open _root_.MeasureTheory TimeGroup Schatten FundamentalCurve
open scoped NNReal ENNReal FourierTransform

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] [Wave K]

def showTile (ρ : UDual K) (F : ℝ → Op ρ) (z : TimeGroup K) :=
  standardBracket.B ρ (F z.1.toAdd) (compactOp ρ z.2)

def tileCost (ρ : UDual K) (F : ℝ → Op ρ) : ℝ≥0∞ :=
  ∫⁻ t, weight' ρ t * eTraceNorm (𝓕 F t)

variable (K) in
def PairEstimate : Prop :=
  ∀ (ρ σ : UDual K) (F : ℝ → Op ρ) (G : ℝ → Op σ),
    Continuous F → HasCompactSupport F → Integrable (𝓕 F) →
    Continuous G → HasCompactSupport G → Integrable (𝓕 G) →
    weightedGauge' K (showTile ρ F * showTile σ G) ≤ tileCost ρ F * tileCost σ G

variable {f g : TimeGroup K → ℂ}

private lemma sum_bound [SFinite (Wave.omega K)] {I : Type} [Countable I]
    {F : I → TimeGroup K → ℂ}
    (h : ∀ i, Test (F i))
    (hs : ∀ ρ t, HasSum (fun i => transform (F i) ρ t) (transform f ρ t)) :
    weightedGauge' K f ≤ ∑' i, weightedGauge' K (F i) := by
  unfold weightedGauge'
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun ρ => ?_
  have m i : Measurable (fun t => weight' ρ t * fee (F i) ρ t) :=
    (measurable_weight' _).mul (measurable_fee (h i) _)
  rw [ENNReal.tsum_mul_left, ← lintegral_tsum (fun i => (m i).aemeasurable)]
  refine mul_le_mul_right (lintegral_mono fun t => ?_) _
  rw [ENNReal.tsum_mul_left]
  refine mul_le_mul_right ?_ _
  let L := (TC.ofFiniteDom ℂ ρ.Space ρ.Space).toContinuousLinearMap
  have cost x : eTraceNorm x = ‖L x‖ₑ := TC.eTraceNorm_val (L x)
  simp_rw [fee, cost]
  rw [← (L.hasSum (hs ρ t)).tsum_eq]
  exact enorm_tsum_le_tsum_enorm

omit [MeasurableSpace K] [BorelSpace K] [Wave K] in
lemma test_tile (ρ : UDual K) {F : ℝ → Op ρ} (hf : Continuous F)
    (hc : HasCompactSupport F) : Test (showTile ρ F) where
  cont := by
    unfold showTile
    have := continuous_compactOp ρ
    fun_prop
  supp := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((show IsCompact (tsupport F) from hc).image
        (by fun_prop : Continuous (Multiplicative.ofAdd : ℝ → _)) |>.prod isCompact_univ)
      (fun z hz => ⟨⟨z.1.toAdd, subset_tsupport _ ?_, rfl⟩, Set.mem_univ _⟩)
    intro h
    exact hz (by simp [showTile, h])

omit [Wave K] in
private lemma pane_compact (ρ : UDual K) (h : Test f) :
    HasCompactSupport (pane (compactOp ρ) f) :=
  let ⟨_,hs⟩ := h.box
  (inside_pane hs).compact

omit [Wave K] in
private lemma part_test (ρ : UDual K) (h : Test f) :
    Test (standardBracket.part f ρ) :=
  test_tile ρ (continuous_pane (continuous_compactOp ρ) h) (pane_compact _ h)

private lemma sum_one [T2Space K] [SecondCountableTopology K]
    [SFinite (Wave.omega K)] (h : Light f) (hg : Test g) :
    weightedGauge' K (f*g) ≤ ∑' ρ : UDual K, ρ.dim *
      weightedGauge' K (standardBracket.part f ρ * g) := by
  let a (i : UDual K) : ℝ≥0∞ := i.dim * modePrice f i
  let F (i : UDual K) := (i.dim : ℂ) • (standardBracket.part f i * g)
  have ha : (∑' i, a i) ≠ ⊤ := h.finite.ne
  have hF i : Test (F i) := (hg.mul (part_test i h.test).cont).smul _
  refine (sum_bound hF ?_).trans ?_
  · intro ρ t
    refine hasSum_integral_of_dominated_convergence
      (fun i z => (a i).toReal * ‖g z‖)
      (fun i => ((transform_view ρ).int (hF i) t).aestronglyMeasurable)
      ?_ (ae_of_all _ fun z => (ENNReal.summable_toReal ha).mul_right _)
      ?_ (ae_of_all _ fun z => ?_)
    · intro i
      refine ae_of_all _ fun z => ?_
      dsimp [F]
      rw [norm_smul, ← mul_assoc, norm_mul]
      refine (mul_le_of_le_one_right (by positivity) (norm_xi_le ..)).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [← ENNReal.ofReal_le_iff_le_toReal (ENNReal.ne_top_of_tsum_ne_top ha i), ofReal_norm]
      exact standardBracket.part_le h i z
    · simp_rw [tsum_mul_right]
      exact (hg.cont.integrable_of_hasCompactSupport hg.supp).norm.const_mul _
    · simp only [F, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, ← mul_assoc]
      exact ((standardBracket.sum standardBracket_complete h z).mul_right _).smul_const _
  · have e (n : ℕ) : ‖(n : ℂ)‖ₑ = n := by rw [← ofReal_norm]; simp
    simp [F, weightedGauge'_smul, e]

private lemma cost_sum (h : Test f) :
    weightedGauge' K f = ∑' ρ : UDual K, ρ.dim * tileCost ρ (pane (compactOp ρ) f) := by
  unfold weightedGauge' tileCost
  simp_rw [← fun ρ => (transform_view ρ).ft h]
  rfl

private lemma intPaneHat (ρ : UDual K) (h : Light f) :
    Integrable (𝓕 (pane (compactOp ρ) f)) := by
  rw [← (transform_view ρ).ft h.test]
  exact h.int ρ

theorem PairEstimate.mul [T2Space K] [SecondCountableTopology K]
    [SFinite (Wave.omega K)] (pair : PairEstimate K) (hf : Light f) (hg : Light g) :
    weightedGauge' K (f*g) ≤ weightedGauge' K f * weightedGauge' K g := by
  refine (sum_one hf hg.test).trans ?_
  rw [cost_sum hf.test, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun ρ => ?_
  rw [mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [mul_comm _ g]
  refine (sum_one hg (part_test ρ hf.test)).trans ?_
  rw [cost_sum hg.test, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun σ => ?_
  rw [mul_left_comm (tileCost ..)]
  refine mul_le_mul_right ?_ _
  rw [mul_comm (standardBracket.part g σ)]
  exact pair ρ σ _ _
    (continuous_pane (continuous_compactOp _) hf.test)
    (pane_compact _ hf.test) (intPaneHat _ hf)
    (continuous_pane (continuous_compactOp _) hg.test)
    (pane_compact _ hg.test) (intPaneHat _ hg)

end

/-! ## Gauge of one compact type -/

open _root_.MeasureTheory TimeGroup Schatten FundamentalCurve
open scoped NNReal ENNReal FourierTransform

open scoped Analysis.Langlands.Frobenius
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] [Wave K]

variable (ρ : UDual K) {F : ℝ → Op ρ}

private def scaledTile (ρ : UDual K) (F : ℝ → Op ρ) :=
  (ρ.dim : ℂ) • showTile ρ F

omit [Wave K] in
private lemma tile_pane (σ : UDual K) (x) :
    pane (compactOp σ) (scaledTile ρ F) x =
      matrixOp (σ.fourier (ρ.poly (matrixOp.symm (F x)))) := by
  have e (k) :
      scaledTile ρ F (Multiplicative.ofAdd x,k) =
        ρ.poly (matrixOp.symm (F x)) k := by
    rw [UDual.poly_apply, ← trace_matrixOp, matrixOp_mul,
      ContinuousLinearEquiv.apply_symm_apply,
      scaledTile, Pi.smul_apply, showTile, standardBracket_eq]
    rfl
  rw [UDual.fourier, URep.fourier, ← ContinuousLinearEquiv.integral_comp_comm]
  simp_rw [map_smul, pane, e]
  rfl

lemma gauge_tile (hf : Continuous F) (hc : HasCompactSupport F) :
    weightedGauge' K (showTile ρ F) = tileCost ρ F := by
  have ht : Test (scaledTile ρ F) := (test_tile ρ hf hc).smul _
  apply (ENNReal.mul_right_inj
      (a := ρ.dim) (by exact_mod_cast (dim_pos ρ).ne') (by simp)).mp
  have e : ‖(ρ.dim : ℂ)‖ₑ = ρ.dim := by rw [← ofReal_norm]; simp
  rw [← e, ← weightedGauge'_smul, e]
  change weightedGauge' K (scaledTile ρ F) = _
  rw [weightedGauge', tsum_eq_single ρ]
  · have p : pane (compactOp ρ) (scaledTile ρ F) = F := by
      funext x
      rw [tile_pane, UDual.fourier_poly, ContinuousLinearEquiv.apply_symm_apply]
    simp_rw [fee, (transform_view ρ).ft ht, p]
    rfl
  · intro σ h
    have p : pane (compactOp σ) (scaledTile ρ F) = 0 := by
      funext x
      rw [tile_pane, σ.fourier_poly_ne h, map_zero]
      rfl
    simp_rw [fee, (transform_view σ).ft ht, p]
    simp [Real.fourier_eq, Circle.smul_def]

open Sampling

lemma fourier_bilin {X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (L : X →L[ℂ] Y →L[ℂ] Z) {f : ℝ → X} {g : ℝ → Y}
    (hf : Integrable f) (hg : Integrable g) (cg : Continuous g)
    (ig : Integrable (𝓕 g)) (t) :
    𝓕 (fun x => L (f x) (g x)) t = ∫ s, L (𝓕 f s) (𝓕 g (t-s)) := by
  let h := fun s => 𝓕 g (t-s)
  have inv x : 𝓕 h x = e (-(x*t)) • g x := by
    rw [show h = fun s => (fun w => 𝓕 g (-w)) (s + -t) by
      funext s; dsimp [h]; rw [neg_add_rev]; simp [sub_eq_add_neg],
      fourier_translate (fun w => 𝓕 g (-w)), ← Real.fourierInv_eq_fourier_comp_neg,
      cg.fourierInv_fourier_eq hg ig, neg_mul, mul_comm t x]
  have flip : (∫ s, L (𝓕 f s) (h s)) = ∫ x, L (f x) (𝓕 h x) := by
    simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (L := innerₗ ℝ) L Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
      (show Integrable h from ig.comp_sub_left t)
  change _ = ∫ s, L (𝓕 f s) (h s)
  rw [flip, fourier_eq]
  simp_rw [inv, map_smul]

/-- Data for expanding the product of two tiles as a finite sum of tiles,
with controlled cost. -/
structure Fusion (ρ σ : UDual K) where
  I : Type
  [finite : Fintype I]
  tau : I → UDual K
  route : ∀ i, Op ρ →L[ℂ] Op σ →L[ℂ] Op (tau i)
  trace_id (x y k) :
    trace (x ∘L compactOp ρ k) * trace (y ∘L compactOp σ k) =
      ∑ i, trace (route i x y ∘L compactOp (tau i) k)
  fee (x y) :
    ∑ i, eTraceNorm (route i x y) ≤ eTraceNorm x * eTraceNorm y
  weight_le (i s t) : weight' (tau i) (s+t) ≤ weight' ρ s * weight' σ t

attribute [instance] Fusion.finite

variable {ρ} {σ : UDual K} {G : ℝ → Op σ}

omit [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K] in
private lemma fusion_le (A : Fusion ρ σ) x y s t :
    ∑ i, weight' (A.tau i) t * eTraceNorm (A.route i x y) ≤
      weight' ρ s * eTraceNorm x * (weight' σ (t-s) * eTraceNorm y) := by
  rw [mul_mul_mul_comm]
  refine le_trans ?_ (mul_le_mul_right (A.fee x y) _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_left ?_ _
  simpa using A.weight_le i s (t-s)

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [Wave K] in
private lemma fee_cont : Continuous (fun x : Op ρ => eTraceNorm x) := by
  let L := TC.ofFiniteDom ℂ ρ.Space ρ.Space
  convert L.continuous.enorm using 1
  exact funext fun x => TC.eTraceNorm_val (L x)

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [Wave K] in
private lemma fee_integral (f : ℝ → Op ρ) :
    eTraceNorm (∫ x, f x) ≤ ∫⁻ x, eTraceNorm (f x) := by
  let L := TC.ofFiniteDom ℂ ρ.Space ρ.Space
  have e x : eTraceNorm x = ‖L x‖ₑ := TC.eTraceNorm_val (L x)
  simp_rw [e]
  rw [← L.integral_comp_comm]
  exact enorm_integral_le_lintegral_enorm _

variable [SFinite (Wave.omega K)]

omit [IsTopologicalGroup K] [CompactSpace K] in
private lemma tmeas (h : Integrable F) :
    Measurable (fun t => weight' ρ t * eTraceNorm (𝓕 F t)) :=
  (measurable_weight' _).mul (fee_cont.comp (continuous_fourier h)).measurable

private lemma lin_conv {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ t, ∫⁻ s, f s * g (t-s)) = (∫⁻ t, f t) * ∫⁻ t, g t := by
  rw [lintegral_lintegral_swap]
  · rw [← lintegral_mul_const _ hf]
    refine lintegral_congr fun s => ?_
    have m : Measurable (fun x => g (x - s)) := hg.comp (measurable_id.sub_const s)
    rw [lintegral_const_mul _ m]
    simp only [sub_eq_add_neg]
    rw [lintegral_add_right_eq_self]
  · exact ((hf.comp measurable_snd).mul
      (hg.comp (measurable_fst.sub measurable_snd))).aemeasurable

omit [IsTopologicalGroup K] [CompactSpace K] in
private lemma routes_le (A : Fusion ρ σ)
    (hf : Integrable F) (hg : Integrable G) (cg : Continuous G)
    (ig : Integrable (𝓕 G))
    (hi : ∀ i, Integrable (fun x => A.route i (F x) (G x))) :
    ∑ i, tileCost (A.tau i) (fun x => A.route i (F x) (G x)) ≤
      tileCost ρ F * tileCost σ G := by
  unfold tileCost
  rw [← lin_conv (tmeas hf) (tmeas hg),
    ← lintegral_finsetSum _ (fun i _ => tmeas (hi i))]
  refine lintegral_mono fun t => ?_
  refine le_trans ?_ (lintegral_mono fun s => fusion_le A (𝓕 F s) (𝓕 G (t-s)) s t)
  have m i : Measurable (fun s => eTraceNorm (A.route i (𝓕 F s) (𝓕 G (t-s)))) :=
    (fee_cont.comp (((A.route i).continuous.comp (continuous_fourier hf)).clm_apply
      ((continuous_fourier hg).comp (by fun_prop)))).measurable
  rw [lintegral_finsetSum]
  case hf => exact fun i _ => measurable_const.mul (m i)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [lintegral_const_mul _ (m i), fourier_bilin _ hf hg cg ig]
  exact mul_le_mul_right (fee_integral _) _

private lemma gauge_finset {I : Type} (s : Finset I) {f : I → TimeGroup K → ℂ}
    (h : ∀ i, Test (f i)) :
    Test (∑ i ∈ s, f i) ∧
    weightedGauge' K (∑ i ∈ s, f i) ≤ ∑ i ∈ s, weightedGauge' K (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    refine ⟨Test.zero, ?_⟩
    simpa using (weightedGauge'_smul (K := K) 0 0).le
  | insert i s hin ih =>
    rw [Finset.sum_insert hin, Finset.sum_insert hin]
    exact ⟨(h _).add ih.1, (weightedGauge'_add (h _) ih.1).trans (add_le_add le_rfl ih.2)⟩

theorem pair_fusion (h : ∀ ρ σ : UDual K, Nonempty (Fusion ρ σ)) :
    PairEstimate K := by
  intro ρ σ F G hf hc _ hg hd ig
  obtain ⟨A⟩ := h ρ σ
  let B i x := A.route i (F x) (G x)
  have c i : Continuous (B i) := by unfold B; fun_prop
  have s i : HasCompactSupport (B i) := by
    refine HasCompactSupport.of_support_subset_isCompact hc fun x hx =>
      subset_tsupport _ fun hz => hx ?_
    simp [B, hz]
  have e :
      showTile ρ F * showTile σ G = ∑ i, showTile (A.tau i) (B i) := by
    ext z
    simp only [Pi.mul_apply, Finset.sum_apply, showTile, standardBracket_eq]
    exact A.trace_id ..
  rw [e]
  refine (gauge_finset _ (fun i => test_tile (A.tau i) (c i) (s i))).2.trans ?_
  simp_rw [fun i => gauge_tile _ (c i) (s i)]
  exact routes_le A (hf.integrable_of_hasCompactSupport hc)
    (hg.integrable_of_hasCompactSupport hd) hg ig
    (fun i => (c i).integrable_of_hasCompactSupport (s i))

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc

module

public import OAI.Yamabe.Surgery.ToricCorner.BoundsLemmas
public import OAI.Yamabe.Surgery.ToricCorner.ShearFar

namespace OAI

/-! Pointwise toric bounds depend only on first jets. -/

public section
noncomputable section
open scoped Matrix ContDiff
open Filter Topology

namespace Yamabe.Surgery.ToricCorner
namespace Shear

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

structure JetEq (f g : E → F) (x : E) : Prop where
  val : f x = g x
  common : ∃ T : E →L[ℝ] F, HasFDerivAt f T x ∧ HasFDerivAt g T x

variable {x : E} {f g : E → F}

theorem JetEq.fderiv_eq (h : JetEq f g x) : fderiv ℝ f x = fderiv ℝ g x := by
  obtain ⟨_, h1, h2⟩ := h.common
  exact h1.fderiv.trans h2.fderiv.symm

theorem JetEq.post (h : JetEq f g x) {u : F → G} (hu : DifferentiableAt ℝ u (f x)) :
    JetEq (u ∘ f) (u ∘ g) x := by
  obtain ⟨_, h1, h2⟩ := h.common
  refine ⟨congrArg u h.val, _, hu.hasFDerivAt.comp x h1, HasFDerivAt.comp x ?_ h2⟩
  rw [← h.val]
  exact hu.hasFDerivAt

theorem JetEq.post₂ (h : JetEq f g x) {u : F × E → G} (hu : DifferentiableAt ℝ u (f x, x)) :
    JetEq (fun y => u (f y, y)) (fun y => u (g y, y)) x := by
  have h' : JetEq (fun y => (f y,y)) (fun y => (g y,y)) x := by
    obtain ⟨_, h1, h2⟩ := h.common
    exact ⟨Prod.ext h.val rfl, _, h1.prodMk (hasFDerivAt_id x), h2.prodMk (hasFDerivAt_id x)⟩
  exact h'.post hu

theorem JetEq.pre {v : G → E} {y : G} (h : JetEq f g (v y)) (hv : DifferentiableAt ℝ v y) :
    JetEq (f ∘ v) (g ∘ v) y := by
  obtain ⟨_, h1, h2⟩ := h.common
  exact ⟨h.val, _, h1.comp y hv.hasFDerivAt, h2.comp y hv.hasFDerivAt⟩

theorem JetEq.of_deriv {f g : ℝ → ℝ} {x d : ℝ} (he : f x = g x)
    (hf : HasDerivAt f d x) (hg : HasDerivAt g d x) : JetEq f g x :=
  ⟨he, _, hf.hasFDerivAt, hg.hasFDerivAt⟩

theorem JetEq.grad {f g : Vec → ℝ} {p} (h : JetEq f g p) : grad2 f p = grad2 g p := by
  unfold grad2
  rw [h.fderiv_eq]

section
variable {f g : Vec → MetricCoefficients} {p : Vec}

theorem JetEq.eq_P (h : JetEq f g p) : normalizedCurl f p = normalizedCurl g p := by
  have hc : curlVec f p = curlVec g p := by
    have he (i j : Fin 2) : grad2 (fun y => (f y).1 i j) p = grad2 (fun y => (g y).1 i j) p :=
      (h.post (u := fun d => d.1 i j) (by fun_prop)).grad
    funext i
    rw [curlVec, curlVec, he, he]
  rw [normalizedCurl, normalizedCurl, hc, h.val]

theorem JetEq.eq_Q (h : JetEq f g p) : defectNorm f p = defectNorm g p := by
  have he : grad2 (fun y => (f y).2) p = grad2 (fun y => (g y).2) p :=
    (h.post (u := Prod.snd) (by fun_prop)).grad
  rw [defectNorm, defectNorm, defectVec, defectVec, he, h.val]

theorem JetEq.eq_gR (h : JetEq f g p) (hg : (f p).IsPositive) :
    logWeightGradientNorm f p = logWeightGradientNorm g p := by
  have he : grad2 (fun y => (f y).logWeight) p = grad2 (fun y => (g y).logWeight) p :=
    (h.post ((hg.logWeight_contDiffAt (n := 1)).differentiableAt (by simp))).grad
  rw [logWeightGradientNorm, logWeightGradientNorm, he, h.val]

theorem JetEq.bounds {C X Y} (h : JetEq f g p) (hb : Bounds f p C X Y) : Bounds g p C X Y :=
  ⟨h.val ▸ hb.good, h.val ▸ hb.lower, h.val ▸ hb.upper, h.val ▸ hb.balanced,
    h.eq_P ▸ hb.p_le, h.eq_Q ▸ hb.q_le, h.eq_gR hb.good ▸ hb.grad⟩

theorem JetEq.tiny {ε} (h : JetEq f g p) (ht : SmallDefects f p ε) : SmallDefects g p ε :=
  ⟨h.eq_P ▸ ht.1, h.eq_Q ▸ ht.2⟩
end

end Shear
end Yamabe.Surgery.ToricCorner

end
end
end OAI

namespace OAI

/-!
# Stability of the normalized shear strip

Here the reference point is (1,1). The pitch is also in normalized units,
hence stays in a fixed compact interval away from zero. There is no stretch
on this strip. We only need the first jet of the pitch and work first in a
finite-dimensional affine-pitch model. We also clamp a cutoff parameter.
With those reductions the limit problem has compact parameters.

The (normalized) shear amount A is the one small parameter. At A = 0
the field is exactly cuspidal near (1,1) and the displaced transverse
coordinate is simply the second coordinate. Stability now gives uniform
bounds on some neighborhood of A = 0. This is the only place where we
need an aspect ratio chosen small depending on the target torsion.
-/

noncomputable section
open scoped Matrix ContDiff
open Filter Topology

namespace Yamabe.Surgery.ToricCorner.Shear

@[expose] public def dev (A : ℝ) (p : Vec) : ℝ := p 1 + A * p 0

@[expose] public def cutoff (ρ : ℝ) (p : Vec) : ℝ :=
  Real.smoothTransition (2 - ρ * p 1)

/-- Normalized shear strip, with pitch σ as a function of the developed coordinate. -/
@[expose] public def model (A : ℝ) (σ : ℝ → ℝ) (ρ : ℝ) (p : Vec) : MetricCoefficients :=
  recipe A (σ (dev A p)) (cutoff ρ p) 1 p

public theorem dev_one (A : ℝ) : dev A 1 = 1 + A := by simp [dev]

open Set

variable {A C ε : ℝ}

private abbrev Params := ℝ × ℝ × ℝ

private def box : Set Params :=
  Icc (1/(3 * ExceptionalProfile.cut)) (1/2) ×ˢ (Icc 0 12 ×ˢ Icc 0 3)

private def slopeModel (A : ℝ) (b : Params) (u : ℝ) : ℝ :=
  b.1 + b.2.1 * (u - (1 + A))

private theorem slopeModel_one (A : ℝ) (b : Params) :
    slopeModel A b (1 + A) = b.1 := by simp [slopeModel]

private def family (z : ℝ × Params) : Vec → MetricCoefficients :=
  model z.1 (slopeModel z.1 z.2) z.2.2.2

variable {b : Params}

private theorem pitch_pos (hb : b ∈ box) : 0 < b.1 :=
  lt_of_lt_of_le (div_pos one_pos (mul_pos (by norm_num) cut_pos)) hb.1.1

private theorem family_smooth (hb : b ∈ box) :
    ContDiffAt ℝ ∞ (Function.uncurry family) ((0,b),1) := by
  unfold Function.uncurry family model
  apply recipe_smooth
  · fun_prop
  · unfold slopeModel dev; fun_prop
  · unfold cutoff; fun_prop
  · fun_prop
  · fun_prop
  · simpa only [dev_one, slopeModel_one] using pitch_pos hb
  · simp [disp]

private theorem family_zero (hb : b ∈ box) : family (0,b) =ᶠ[𝓝 1] cusp := by
  let s (p : Vec) := slopeModel 0 b (dev 0 p)
  have hs : ContinuousAt s 1 := by unfold s slopeModel dev; fun_prop
  have hs1 : s 1 = b.1 := by simp only [s, dev_one, slopeModel_one]
  have hp : 0 < s 1 := hs1 ▸ pitch_pos hb
  have ht : s 1 < (1 : Vec) 0 := hs1 ▸ hb.1.2.trans_lt (by norm_num)
  filter_upwards [hs.eventually (lt_mem_nhds hp),
    hs.eventually_lt (continuous_apply 0).continuousAt ht] with p hpos hlt
  exact recipe_zero hpos (hlt.le.trans (le_abs_self _)) _

private theorem family_near (hb : b ∈ box) (hC : CuspLaw C) (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 ((0:ℝ),b), disp z.1 z.2.1 1 ≠ 0 ∧
      Bounds (family z) 1 (C+1) 1 1 ∧ SmallDefects (family z) 1 ε := by
  obtain ⟨hbound,ht⟩ := hC 1 zero_lt_one zero_lt_one
  have hm := Bounds.stability (x := ((0,b),1))
    (hbound.congr (family_zero hb)) (ht.congr (family_zero hb))
    ((family_smooth hb).of_le (by simp)) (lt_add_one C) hε
  have hc : ContinuousAt (fun z : ℝ × Params => disp z.1 z.2.1 1) (0,b) :=
    (disp_smooth contDiffAt_fst contDiffAt_snd.fst contDiffAt_const (pitch_pos hb)).continuousAt
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hm,
    hc.eventually_ne (show _ ≠ 0 by simp [disp])] with z hz hn
  exact ⟨hn,hz (recipe_symm _ _ _ _ _ |>.apply _ _)⟩

private theorem tube {P : ℝ × Params → Prop}
    (h : ∀ b ∈ box, ∀ᶠ z in 𝓝 ((0:ℝ),b), P z) :
    ∃ η : ℝ, 0 < η ∧ ∀ A : ℝ, |A| < η → ∀ b ∈ box, P (A,b) := by
  have hc : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hs : {(0:ℝ)} ×ˢ box ⊆ interior {z | P z} := by
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    change a = 0 at ha
    subst a
    exact mem_interior_iff_mem_nhds.mpr (h _ hb)
  obtain ⟨u,v,hu,-,hu₀,hv,hsub⟩ := generalized_tube_lemma isCompact_singleton hc isOpen_interior hs
  obtain ⟨η,hη,hball⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (hu₀ rfl))
  refine ⟨η,hη,fun A hA b hb => interior_subset (hsub ⟨hball ?_, hv hb⟩)⟩
  simpa [Metric.mem_ball, Real.dist_eq] using hA

private theorem clamp_cutoff (ρ : ℝ) : ∃ ρ' ∈ Icc (0:ℝ) 3, cutoff ρ =ᶠ[𝓝 1] cutoff ρ' := by
  rcases le_total ρ 0 with h|h
  · refine ⟨0,⟨le_rfl,by norm_num⟩,?_⟩
    have hp : 0 < (1 : Vec) 1 := zero_lt_one
    filter_upwards [(continuous_apply 1).continuousAt.eventually (lt_mem_nhds hp)] with p hp
    have hmul := mul_nonpos_of_nonpos_of_nonneg h hp.le
    unfold cutoff
    rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith)]
  rcases le_total ρ 3 with h'|h'
  · exact ⟨ρ,⟨h,h'⟩, .rfl⟩
  · refine ⟨3,⟨by norm_num,le_rfl⟩,?_⟩
    have hp : 2/3 < (1 : Vec) 1 := by norm_num
    filter_upwards [(continuous_apply 1).continuousAt.eventually (lt_mem_nhds hp)] with p hp
    have hmul := mul_le_mul_of_nonneg_right h' (show 0 ≤ p 1 by linarith)
    unfold cutoff
    rw [Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith)]

private theorem family_jet {σ : ℝ → ℝ} (hs : 0 < b.1) (hne : disp A b.1 1 ≠ 0)
    (hv : b.1 = σ (1 + A)) (hd : HasDerivAt σ b.2.1 (1 + A)) :
    JetEq (family (A,b)) (model A σ b.2.2) 1 := by
  have hj : JetEq (slopeModel A b) σ (dev A 1) := by
    rw [dev_one]
    apply JetEq.of_deriv ((slopeModel_one _ _).trans hv) _ hd
    simpa only [mul_one] using! (((hasDerivAt_id' (1+A)).sub_const (1+A)).const_mul b.2.1).const_add b.1
  let f (z : ℝ × Vec) := recipe A z.1 (cutoff b.2.2 z.2) 1 z.2
  have hf : ContDiffAt ℝ ∞ f (b.1,1) :=
    recipe_smooth contDiffAt_const contDiffAt_fst (by unfold cutoff; fun_prop)
      contDiffAt_const contDiffAt_snd hs hne
  have hdv : DifferentiableAt ℝ (dev A) 1 := by unfold dev; fun_prop
  apply (hj.pre hdv).post₂ (u := f)
  simpa only [Function.comp_apply, dev_one, slopeModel_one] using hf.differentiableAt (by simp)

/-- Uniform stability for the normalized strip. Only the value and derivative
of the pitch at the point are restricted. -/
public theorem model_stability (hC : CuspLaw C) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (A : ℝ) (σ : ℝ → ℝ) (t ρ : ℝ), |A| < η →
      σ (1+A) ∈ Icc (1/(3 * ExceptionalProfile.cut)) (1/2) → HasDerivAt σ t (1+A) → t ∈ Icc 0 12 →
      disp A (σ (1+A)) 1 ≠ 0 ∧
      Bounds (model A σ ρ) 1 (C+1) 1 1 ∧ SmallDefects (model A σ ρ) 1 ε := by
  obtain ⟨η,hη,h⟩ := tube fun _ hb => family_near hb hC hε
  refine ⟨η,hη,?_⟩
  intro A σ t ρ hA hs hd ht
  obtain ⟨ρ',hρ,he⟩ := clamp_cutoff ρ
  let b : Params := (σ (1+A), t, ρ')
  have hb : b ∈ box := ⟨hs,ht,hρ⟩
  obtain ⟨hne,hbound,htiny⟩ := h A hA b hb
  have hj := family_jet (pitch_pos hb) hne rfl hd
  have heq : model A σ ρ =ᶠ[𝓝 1] model A σ ρ' := by
    filter_upwards [he] with p hp
    rw [model, model, hp]
  exact ⟨hne,(hj.bounds hbound).congr heq,(hj.tiny htiny).congr heq⟩

end Yamabe.Surgery.ToricCorner.Shear

end

end OAI

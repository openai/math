module

public import OAI.Yamabe.Manifolds.AtlasLocalCharts
import OAI.Yamabe.Manifolds.LocalInverse
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import OAI.Yamabe.Manifolds.Smooth.Operations
import OAI.Yamabe.Manifolds.AtlasLocalDifferential

/-!
Symmetrize a local parametrization across a seam while preserving invertibility of its
differential.
-/

namespace OAI

noncomputable section

namespace Yamabe.LowerBound.IdealTriangle.Symmetrization

open Set Filter Topology Yamabe.Manifolds ContinuousLinearMap
open scoped ContDiff

local notation "E" => ℝ × ℝ

private def bump : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
private def weight (x : ℝ) : ℝ := bump x / 2

@[expose] public def reflection : E →L[ℝ] E := (fst ..).prod (-snd ℝ ℝ ℝ)

/-- Interpolate with reflection. -/
public def blend (f : E → E) (d : ℝ) (x : E) : E :=
  f x + weight (d⁻¹ * x.2) • (reflection (f (reflection x)) - f x)

public theorem reflection_apply (x : E) : reflection x = (x.1, -x.2) := rfl

public theorem reflection_fix {x : E} (hx : x.2 = 0) : reflection x = x := by
  ext <;> simp [reflection_apply, hx]

public theorem reflection_reflection (x : E) : reflection
    (reflection x) = x := by simp [reflection_apply]

private theorem smooth_weight : ContDiff ℝ ∞ weight :=
  bump.contDiff.div_const _

/-- Difference to the reflected map. -/
private def symmetryDefect (f : E → E) (x : E) : E := reflection (f (reflection x)) - f x

variable {f : E → E} {x : E}

private theorem smoothAt_symmetryDefect (hx : x.2 = 0) (hf : SmoothAt ⊤ f x) : SmoothAt ⊤
    (symmetryDefect f) x := by
  have hR : Smooth ⊤ reflection := smooth_iff.mpr reflection.contDiff
  exact ((hR _).comp (hf.comp_of_eq (hR x) (reflection_fix hx))).sub hf

section Derivative

local notation "D" => fderiv ℝ

variable {α : Type} {l : Filter α} {y : α → E} {d : α → ℝ} {t : ℝ}

/-- Jump between map and reflection, on the strip scale. -/
private theorem symmetryDefect_limit (hx : x.2 = 0) (hf : SmoothAt ⊤ f x)
    (hm : ∀ᶠ p in 𝓝 x, p.2 = 0 → (f p).2 = 0)
    (hy : Tendsto y l (𝓝 x)) (ht : Tendsto (fun a => (d a)⁻¹ * (y a).2) l (𝓝 t)) :
    Tendsto (fun a => (d a)⁻¹ • symmetryDefect f (y a)) l (𝓝 (D (symmetryDefect f) x (0, t))) := by
  let z (a : α) : E := ((y a).1, 0)
  have hz : Tendsto z l (𝓝 x) := by
    rw [show x = (x.1, 0) by simp [← hx]]
    exact hy.fst_nhds.prodMk_nhds tendsto_const_nhds
  have hd := (smoothAt_symmetryDefect hx hf).contDiffAt.hasStrictFDerivAt (by simp)
  have he := (Asymptotics.isBigO_refl (fun a => (d a)⁻¹) l).smul_isLittleO
    (hd.isLittleO.comp_tendsto (hy.prodMk_nhds hz))
  have hl : Tendsto (fun a => (d a)⁻¹ • (y a - z a)) l (𝓝 (0, t)) := by
    simp [z, Prod.smul_mk, Prod.sub_def]
    exact tendsto_const_nhds.prodMk_nhds ht
  have he' := he.norm_right.tendsto_zero_of_tendsto hl.norm
  have h := he'.add (((D (symmetryDefect f) x).continuous.tendsto _).comp hl)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [hz.eventually hm] with a ha
  have hj : symmetryDefect f (z a) = 0 := by
    rw [symmetryDefect, reflection_fix (show (z a).2 = 0 from rfl), reflection_fix (ha rfl), sub_self]
  simp [hj, smul_sub]

/-- The limiting corrections to the derivative are shears. -/
private def limitJet (A B : E →L[ℝ] E) (s : ℝ) (v : E) : E →L[ℝ] E :=
  A + (weight s • B + (deriv weight s) • smulRightL ℝ E E (snd ℝ ℝ ℝ) v)

private theorem blend_jet (hf : SmoothAt ⊤ f x) (hj : SmoothAt ⊤ (symmetryDefect f) x) (r : ℝ) :
    SmoothAt ⊤ (blend f r) x ∧ D (blend f r) x =
      limitJet (D f x) (D (symmetryDefect f) x) (r⁻¹ * x.2) (r⁻¹ • symmetryDefect f x) := by
  let n : E →L[ℝ] ℝ := r⁻¹ • snd ℝ ℝ ℝ
  have hs : Smooth ⊤ (weight ∘ n) := smooth_iff.mpr (smooth_weight.comp n.contDiff)
  refine ⟨hf.add ((hs x).smul hj), ?_⟩
  have df := (hf.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have dj := (hj.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have dw := ((smooth_weight.differentiable (by simp) (n x)).hasDerivAt.comp_hasFDerivAt x
    n.hasFDerivAt)
  refine (df.add (dw.smul dj)).fderiv.trans ?_
  unfold limitJet
  rw [Function.comp_apply]
  congr 2
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [smulRight_apply, smulRightL_apply_apply, n, smul_apply, smul_assoc]
  rw [smul_comm r⁻¹]
  rfl

/-- The derivative is upper triangular. -/
private theorem normal_deriv (hx : x.2 = 0) (hf : SmoothAt ⊤ f x)
    (hm : ∀ᶠ p in 𝓝 x, p.2 = 0 → (f p).2 = 0) (v : E) :
    (D f x v).2 = v.2 * (D f x (0, 1)).2 := by
  let P : E →L[ℝ] E := (fst ℝ ℝ ℝ).prod 0
  have pe : P x = x := Prod.ext rfl hx.symm
  have df := (hf.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have df' : HasFDerivAt f (D f x) (P x) := by rw [pe]; exact df
  have de := (df'.comp x P.hasFDerivAt).snd
  have tl : Tendsto P (𝓝 x) (𝓝 x) := by simpa only [pe] using P.continuous.tendsto x
  have dz := de.unique ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq (by
    filter_upwards [tl.eventually hm] with p hp; exact hp rfl))
  have ez : (D f x (P v)).2 = 0 := DFunLike.congr_fun dz v
  have ev : v = P v + v.2 • (0, 1) := by ext <;> simp [P]
  conv => lhs; rw [ev, map_add, map_smul]
  simp [ez]

private theorem limit_jet_injective (hx : x.2 = 0) (hf : LocalDiffeomorphismAt ⊤ f x)
    (hm : ∀ᶠ p in 𝓝 x, p.2 = 0 → (f p).2 = 0) (s : ℝ) :
    Function.Injective
      (limitJet (D f x) (D (symmetryDefect f) x) s (D (symmetryDefect f) x (0, s))) := by
  let A := D f x
  let B := D (symmetryDefect f) x
  let k := (A (0, 1)).2
  let L := limitJet A B s (B (0, s))
  have ha : Function.Bijective A := by
    simpa only [diff_selfModel] using (hf.of_le le_top).diff_bijective
  have hn (v : E) : (A v).2 = v.2 * k := normal_deriv hx hf.smoothAt hm v
  have hk : k ≠ 0 := by
    obtain ⟨w, hw⟩ := ha.2 (0, 1)
    intro e
    simpa only [hw, e, mul_zero, one_ne_zero] using hn w
  have hb (v : E) : B v = reflection (A (reflection v)) - A v := by
    have df := (hf.smoothAt.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have dr : HasFDerivAt f A (reflection x) := by rw [reflection_fix hx]; exact df
    exact DFunLike.congr_fun
      (((reflection.hasFDerivAt.comp x (dr.comp x reflection.hasFDerivAt)).sub df).fderiv) v
  have hbn (v : E) : (B v).2 = 0 := by simp [hb, reflection_apply, hn]
  have hbt (v : E) (hv : v.2 = 0) : B v = 0 := by
    rw [hb, reflection_fix hv, reflection_fix ((hn v).trans (by simp [hv])), sub_self]
  have hl (v : E) :
      L v = A v + (weight s • B v + deriv weight s • v.2 • B (0, s)) := rfl
  refine (injective_iff_map_eq_zero L).2 ?_
  intro v hv
  have hvk : v.2 * k = 0 := by
    simpa [hl, hbn, hn] using congrArg Prod.snd hv
  have hv2 := (mul_eq_zero.mp hvk).resolve_right hk
  apply ha.1
  simpa [hl, hbt v hv2, hv2] using hv

private theorem blend_regular_aux (hx : x.2 = 0) (hf : LocalDiffeomorphismAt ⊤ f x)
    (hm : ∀ᶠ p in 𝓝 x, p.2 = 0 → (f p).2 = 0)
    (hy : Tendsto y l (𝓝 x)) (ht : Tendsto (fun a => (d a)⁻¹ * (y a).2) l (𝓝 t)) :
    ∀ᶠ a in l, LocalDiffeomorphismAt ⊤ (blend f (d a)) (y a) := by
  let L := limitJet (D f x) (D (symmetryDefect f) x) t (D (symmetryDefect f) x (0, t))
  have hi : Function.Injective L := limit_jet_injective hx hf hm t
  have hj := smoothAt_symmetryDefect hx hf.smoothAt
  have hl : Tendsto (fun a => limitJet (D f (y a)) (D (symmetryDefect f) (y a))
      ((d a)⁻¹ * (y a).2) ((d a)⁻¹ • symmetryDefect f (y a))) l (𝓝 L) :=
    let ha := (hf.smoothAt.contDiffAt.continuousAt_fderiv (by simp)).tendsto.comp hy
    let hb := (hj.contDiffAt.continuousAt_fderiv (by simp)).tendsto.comp hy
    let hw := (smooth_weight.continuous.tendsto _).comp ht
    let hd := ((smooth_weight.continuous_deriv (by simp)).tendsto _).comp ht
    let hv := ((smulRightL ℝ E E (snd ℝ ℝ ℝ)).continuous.tendsto _).comp
      (symmetryDefect_limit hx hf.smoothAt hm hy ht)
    ha.add ((hw.smul hb).add (hd.smul hv))
  have he : ∀ᶠ M in 𝓝 L, ∃ e : E ≃L[ℝ] E, e.toContinuousLinearMap = M :=
    ContinuousLinearEquiv.isOpen.mem_nhds
      ⟨.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
        (LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective hi)), rfl⟩
  filter_upwards [hl.eventually he, hy.eventually hf.smoothAt.eventually, hy.eventually hj.eventually]
    with a ⟨e, heq⟩ h1 h2
  obtain ⟨ha, ed⟩ := blend_jet h1 h2 (d a)
  exact ha.localDiffeomorphismAt_of_equiv_fderiv le_top (ed.trans heq.symm)

end Derivative

private theorem blend_eq_out (f : E → E) {r : ℝ} (hr : 1 < |r⁻¹ * x.2|) :
    blend f r x = f x := by
  have hb : bump (r⁻¹ * x.2) = 0 := bump.zero_of_le_dist (by simpa [bump] using hr.le)
  simp [blend, weight, hb]

/-- Uniform local diffeomorphism property after symmetrizing. -/
public theorem blend_regular (hx : x.2 = 0) (hf : LocalDiffeomorphismAt ⊤ f x)
    (hm : ∀ᶠ p in 𝓝 x, p.2 = 0 → (f p).2 = 0) :
    ∀ᶠ p in 𝓝 x, ∀ r, LocalDiffeomorphismAt ⊤ (blend f r) p := by
  -- Consider arbitrary ultrafilter with spatial projection tending to x.
  apply (mem_prod_top (s := {p | LocalDiffeomorphismAt ⊤ (blend f p.2) p.1})).mp
  apply mem_iff_ultrafilter.mpr
  intro l hl
  have hy : Tendsto Prod.fst (l : Filter (E × ℝ)) (𝓝 x) := tendsto_fst.mono_left hl
  let n (p : E × ℝ) := p.2⁻¹ * p.1.2
  rcases Ultrafilter.eventually_or (f := l) |>.mp (Eventually.of_forall fun p =>
      lt_or_ge 1 |n p|) with h | h
  · filter_upwards [h, hy.eventually hf.eventually] with p hp hfp
    have he : ∀ᶠ q in 𝓝 p.1, 1 < |p.2⁻¹ * q.2| :=
      (continuous_const.mul continuous_snd).abs.continuousAt.eventually
        (eventually_gt_nhds hp)
    exact hfp.congr (he.mono fun _ => blend_eq_out _)
  · obtain ⟨s, _, ht⟩ := isCompact_Icc.ultrafilter_le_nhds' (l.map n)
      (show Icc (-1) 1 ∈ _ from h.mono fun _ hp => abs_le.mp hp)
    exact blend_regular_aux hx hf hm hy (d := Prod.snd) (t := s) ht

public theorem blend_eq (he : f (reflection x) = reflection (f x)) (r : ℝ) :
    blend f r x = f x := by
  simp [blend, he, reflection_reflection]

public theorem blend_far {r : ℝ} (hr : 0 < r) (hx : r < |x.2|) :
    blend f r x = f x :=
  blend_eq_out _ (by
    rwa [abs_mul, abs_inv, abs_of_pos hr, lt_inv_mul_iff₀ hr, mul_one])

public theorem blend_reflect (hx : x.2 = 0) (r : ℝ) :
    ∀ᶠ p in 𝓝 x, blend f r (reflection p) = reflection (blend f r p) := by
  have h : Tendsto (fun p : E => r⁻¹ * p.2) (𝓝 x) (𝓝 0) := by
    simpa [hx] using (tendsto_const_nhds (x := r⁻¹)).mul (continuous_snd.tendsto x)
  have ha : ∀ᶠ p : E in 𝓝 x, weight (r⁻¹ * p.2) = 1 / 2 :=
    (h.eventually bump.eventuallyEq_one).mono fun _ he => congrArg (· / 2) he
  have hR := reflection.continuous.tendsto x
  rw [reflection_fix hx] at hR
  filter_upwards [ha, hR.eventually ha] with p hp hp'
  simp only [blend, hp, hp', map_add, map_smul, map_sub, reflection_reflection]
  module

public theorem blend_mem {s : Set E} (hs : Convex ℝ s)
    (ha : f x ∈ s) (hb : reflection (f (reflection x)) ∈ s) (r : ℝ) :
    blend f r x ∈ s :=
  hs.add_smul_sub_mem ha hb
    ⟨div_nonneg bump.nonneg (by norm_num), by
      exact div_le_one_of_le₀ (bump.le_one.trans (by norm_num)) (by norm_num)⟩

/-- The blend approaches the given seam value uniformly in the scale. -/
public theorem blend_near (hx : x.2 = 0) (hf : ContinuousAt f x)
    (hm : (f x).2 = 0) {P : E → Prop} (hp : ∀ᶠ y in 𝓝 (f x), P y) :
    ∀ᶠ p in 𝓝 x, ∀ r, P (blend f r p) := by
  obtain ⟨d, hd, hP⟩ := Metric.eventually_nhds_iff.mp hp
  have h1 := reflection.continuous.tendsto x
  have h2 := reflection.continuous.tendsto (f x)
  rw [reflection_fix hx] at h1
  rw [reflection_fix hm] at h2
  have he := Metric.ball_mem_nhds (f x) hd
  filter_upwards [hf he, (h2.comp (hf.tendsto.comp h1)) he] with p ha hb r
  exact hP (blend_mem (convex_ball ..) ha hb r)

end Yamabe.LowerBound.IdealTriangle.Symmetrization

end

end OAI

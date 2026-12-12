module

public import OAI.Yamabe.MetricCollapse.RescaledFrame
public import OAI.Yamabe.Manifolds.Riemannian.Christoffel
import OAI.Yamabe.MetricCollapse.SmoothMetrics
import OAI.Yamabe.Manifolds.Riemannian.ConnectionFamilies
import OAI.Yamabe.Manifolds.Riemannian.ScalarCurvature
import OAI.Yamabe.Manifolds.ParameterDomains
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.SpaceCurry
import OAI.Yamabe.Manifolds.FilterLimit.Space
import OAI.Yamabe.Manifolds.BundleTangentFrame
import OAI.Yamabe.Manifolds.BundleLinearEquiv
import OAI.Yamabe.Manifolds.Bundle.Bundle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Scalar curvature estimates from smooth convergence of the metric in rescaled coordinates.
-/

namespace OAI

set_option maxSynthPendingDepth 8

noncomputable section

namespace Yamabe.MetricCollapse

open Manifolds Filter Topology ContinuousLinearMap
open scoped Yamabe.NormedInstances

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ## Smooth divided differences -/

section Mean

open Set
open scoped unitInterval

private def clamp (t : ℝ) : I := projIcc 0 1 zero_le_one t

private def mean : C(I, F) →L[ℝ] F := by
  have hi (f : C(I, F)) :
      IntervalIntegrable (fun t => f (clamp t)) MeasureTheory.volume 0 1 :=
    (f.continuous.comp continuous_projIcc).intervalIntegrable _ _
  exact LinearMap.mkContinuous
    { toFun := fun f : C(I, F) => ∫ t in (0 : ℝ)..1, f (clamp t)
      map_add' := fun f g => intervalIntegral.integral_add (hi f) (hi g)
      map_smul' := fun r f => intervalIntegral.integral_smul r (fun t => f (clamp t)) }
    1 (fun f => by
      change ‖∫ t in (0 : ℝ)..1, f (clamp t)‖ ≤ _
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖f‖)
        (fun t _ => f.norm_coe_le_norm (clamp t))).trans ?_
      simp)

/-- Smooth divided difference applied to a variable vector.
Use the identity when the vector is a multiple of `u - v`. -/
private lemma exists_smooth_difference_quotient [CompleteSpace F] {f : E → F} {x : E}
    (hf : SmoothAt ⊤ f x) :
    ∃ H : (E × E) × E → F, SmoothAt ⊤ H ((x, x), 0) ∧
      ∀ᶠ uv : E × E in 𝓝 (x, x), ∀ r : ℝ,
        H (uv, r • (uv.1 - uv.2)) = r • (f uv.1 - f uv.2) := by
  have hd := smoothAt_fderiv hf
  let z (p : E × E) (t : ℝ) := p.2 + t • (p.1 - p.2)
  let g (p : (E × E) × E) (t : ℝ) := fderiv ℝ f (z p.1 t) p.2
  refine ⟨fun p => mean (toContinuousMap (fun t : I => g p t)), ?_, ?_⟩
  · apply SmoothAt.clm
    refine SmoothAt.curry_toContinuousMap (fun t => ?_)
    have hs : SmoothAt ⊤ (fun q : ((E × E) × E) × Param I => ((Param.val q.2 : I) : ℝ))
        (((x, x), 0), t) :=
      (smooth_from_param (show Continuous (fun s : Param I => ((Param.val s : I) : ℝ)) from
        continuous_subtype_val)).smoothAt.comp smoothAt_snd
    apply SmoothAt.clm_apply _ smoothAt_fst.snd
    exact hd.comp_of_eq
      (smoothAt_fst.fst.snd.add (hs.smul (smoothAt_fst.fst.fst.sub smoothAt_fst.fst.snd))) (by simp [z])
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp (hf.eventually.and hd.eventually)
  have he := Metric.ball_mem_nhds x hr
  filter_upwards [prod_mem_nhds he he] with uv huv r₀
  have hz (t) (ht : t ∈ Icc (0 : ℝ) 1) : z uv t ∈ Metric.ball x r :=
    (convex_ball x r).add_smul_sub_mem huv.2 huv.1 ht
  let p := (uv, r₀ • (uv.1 - uv.2))
  have hc : ContinuousOn (g p) (Icc (0 : ℝ) 1) := fun t ht =>
    (((hb (hz t ht)).2.continuousAt.comp
      (by unfold z; fun_prop)).clm_apply continuousAt_const).continuousWithinAt
  let w (t : ℝ) := r₀ • f (z uv t)
  have hw (t) (ht : t ∈ uIcc (0 : ℝ) 1) : HasDerivAt w (g p t) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have h' := ((hb (hz t ht)).1.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have hz' : HasDerivAt (z uv) (uv.1 - uv.2) t := by
      simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (uv.1 - uv.2)).const_add uv.2
    unfold g p
    rw [map_smul]
    exact (h'.comp_hasDerivAt t hz').const_smul r₀
  change (∫ t in (0 : ℝ)..1, toContinuousMap (fun s : I => g p s) (clamp t)) = _
  trans ∫ t in (0 : ℝ)..1, g p t
  · refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [uIcc_of_le zero_le_one] at ht
    rw [toContinuousMap_eval (show Continuous (fun t : I => g p t) from hc.domRestrict), clamp,
      projIcc_of_mem _ ht]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hw
    (hc.intervalIntegrable_of_Icc zero_le_one)]
  simp [w, z, smul_sub]

end Mean

/-! ## ControlledInFrame families of germs -/

variable {I : Type} {l : Ultrafilter I}

/-- Family of germs extending smoothly to a limiting parameter, with value
there at the origin. No uniform domain required for matching germs. -/
private def HasSmoothLimit (l : Ultrafilter I) (f : I → E → F) (p : F) : Prop :=
  ∃ h : FilterLimit (l : Filter I) × E → F, SmoothAt ⊤ h (.limitPoint, 0) ∧ h (.limitPoint, 0) = p ∧
    ∀ᶠ i in (l : Filter I), ∀ᶠ v in 𝓝 (0 : E), h (.at i, v) = f i v

namespace HasSmoothLimit

variable {f : I → E → F} {p : F}

private lemma congr (hf : HasSmoothLimit l f p) {g : I → E → F}
    (he : ∀ᶠ i in (l : Filter I), ∀ᶠ v in 𝓝 (0 : E), f i v = g i v) : HasSmoothLimit l g p := by
  obtain ⟨h, hs, hp, hf⟩ := hf
  refine ⟨h, hs, hp, ?_⟩
  filter_upwards [hf, he] with i hi hi'
  filter_upwards [hi, hi'] with v hv hv'
  exact hv.trans hv'

private lemma map (hf : HasSmoothLimit l f p) (g : F → G) (hg : SmoothAt ⊤ g p) :
    HasSmoothLimit l (fun i v => g (f i v)) (g p) := by
  obtain ⟨h, hs, rfl, hf⟩ := hf
  refine ⟨_, hg.comp hs, rfl, hf.mono fun i hi => hi.mono fun _ he => congrArg g he⟩

private lemma pair (hf : HasSmoothLimit l f p) {g : I → E → G} {q} (hg : HasSmoothLimit l g q) :
    HasSmoothLimit l (fun i v => (f i v, g i v)) (p, q) := by
  obtain ⟨h, hs, rfl, hf⟩ := hf
  obtain ⟨h', hs', rfl, hg⟩ := hg
  refine ⟨_, hs.prodMk hs', rfl, ?_⟩
  filter_upwards [hf, hg] with i hi hi'
  filter_upwards [hi, hi'] with v hv hv'
  exact Prod.ext hv hv'

private lemma add (hf : HasSmoothLimit l f p) {g : I → E → F} {q} (hg : HasSmoothLimit l g q) :
    HasSmoothLimit l (fun i v => f i v + g i v) (p + q) :=
  (hf.pair hg).map (fun z => z.1 + z.2) (smoothAt_fst.add smoothAt_snd)

private lemma const {q : I → F} (hq : Tendsto q l (𝓝 p)) :
    HasSmoothLimit l (fun i (_ : E) => q i) p := by
  have hs : Smooth ⊤ (FilterLimit.extend q p : FilterLimit (l : Filter I) → F) :=
    smooth_from_param (FilterLimit.continuous_extend.mpr hq)
  exact ⟨_, hs.smoothAt.comp smoothAt_fst, rfl, .of_forall fun _ => .of_forall fun _ => rfl⟩

private lemma id : HasSmoothLimit l (fun _ (v : E) => v) 0 :=
  ⟨_, smoothAt_snd, rfl, .of_forall fun _ => .of_forall fun _ => rfl⟩

private lemma eventually (hf : HasSmoothLimit l f p) {P : F → Prop} (hp : ∀ᶠ x in 𝓝 p, P x) :
    ∀ᶠ i in (l : Filter I), ∀ᶠ v in 𝓝 (0 : E), P (f i v) := by
  obtain ⟨h, hs, rfl, he⟩ := hf
  have h₀ : Tendsto (fun i => ((.at i : FilterLimit (l : Filter I)), (0 : E))) l
      (𝓝 ((.limitPoint : FilterLimit (l : Filter I)), 0)) :=
    FilterLimit.tendsto_at.prodMk_nhds tendsto_const_nhds
  filter_upwards [he, h₀.eventually (eventually_eventually_nhds.mpr
    (hs.continuousAt.eventually hp))] with i hi hi'
  filter_upwards [hi, (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hi'] with v hv hv'
  rwa [← hv]

private lemma scale (hf : HasSmoothLimit l f 0) {r : I → ℝ} {c} (hr : Tendsto r l (𝓝 c)) :
    HasSmoothLimit l (fun i v => r i • f i v) 0 := by
  simpa only [smul_zero] using ((HasSmoothLimit.const hr).pair hf).map
    (fun z => z.1 • z.2) (smoothAt_fst.smul smoothAt_snd)

end HasSmoothLimit

/-- Family varying on the polynomial scale `rate ^ k`. -/
private structure HasRescaledLimit (l : Ultrafilter I) (n : I → ℕ)
    (k : ℕ) (f : I → E → F) (p : F) : Prop where
  center : Tendsto (fun i => f i 0) l (𝓝 p)
  diff : HasSmoothLimit l (fun i v => (rate (n i) ^ k)⁻¹ • (f i v - f i 0)) 0

variable {n : I → ℕ}

namespace HasRescaledLimit

variable {k : ℕ} {f : I → E → F} {p : F}

private lemma compact {r : I → ℝ}
    (hr : ∀ᶠ i in (l : Filter I), r i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ c, Tendsto r l (𝓝 c) := by
  obtain ⟨c, -, hc⟩ := isCompact_Icc.ultrafilter_le_nhds (l.map r)
    (le_principal_iff.mpr (mem_map'.mpr hr))
  exact ⟨c, hc⟩

private lemma rate_limit (l : Ultrafilter I) (n : I → ℕ) :
    ∃ c, Tendsto (fun i => rate (n i)) l (𝓝 c) :=
  compact (.of_forall fun _ => ⟨(rate_pos _).le, rate_le_one _⟩)

private lemma const {c : I → F} (hc : Tendsto c l (𝓝 p)) :
    HasRescaledLimit l n k (fun i (_ : E) => c i) p :=
  ⟨hc, by simp only [sub_self, smul_zero]; exact HasSmoothLimit.const tendsto_const_nhds⟩

private lemma pair (hf : HasRescaledLimit l n k f p) {g : I → E → G} {q}
    (hg : HasRescaledLimit l n k g q) :
    HasRescaledLimit l n k (fun i v => (f i v, g i v)) (p, q) :=
  ⟨hf.center.prodMk_nhds hg.center, hf.diff.pair hg.diff⟩

private lemma hasSmoothLimit (hf : HasRescaledLimit l n k f p) : HasSmoothLimit l f p := by
  obtain ⟨_, hr⟩ := rate_limit l n
  have h := (hf.diff.scale (hr.pow k)).add (HasSmoothLimit.const hf.center)
  simpa only [smul_inv_smul₀ (pow_ne_zero _ (rate_pos _).ne'), sub_add_cancel, zero_add] using h

private lemma map [CompleteSpace G] (hf : HasRescaledLimit l n k f p) (g : F → G)
    (hg : SmoothAt ⊤ g p) :
    HasRescaledLimit l n k (fun i v => g (f i v)) (g p) := by
  refine ⟨hg.continuousAt.tendsto.comp hf.center, ?_⟩
  obtain ⟨H, hs, he⟩ := exists_smooth_difference_quotient hg
  have he₀ : H ((p, p), 0) = 0 := by simpa using he.self_of_nhds 0
  have pair := hf.hasSmoothLimit.pair (HasSmoothLimit.const hf.center)
  have h := (pair.pair hf.diff).map H hs
  rw [he₀] at h
  exact h.congr <| (pair.eventually he).mono fun _ hi => hi.mono fun _ hv => hv _

private lemma drop (hf : HasRescaledLimit l n 3 f p) : HasRescaledLimit l n 2 f p := by
  obtain ⟨_, hr⟩ := rate_limit l n
  refine ⟨hf.center, (hf.diff.scale hr).congr (.of_forall fun i => .of_forall fun v => ?_)⟩
  rw [smul_smul]
  congr 1
  have := rate_pos (n i)
  field_simp

/-- Spending one power of the rate. -/
private lemma amplify {f : I → E → ℝ} {p} (hf : HasRescaledLimit l n 3 f p) :
    HasRescaledLimit l n 2 (fun i v => n i * (f i v - f i 0)) 0 := by
  refine ⟨by simp, ?_⟩
  obtain ⟨_, hr⟩ := rate_limit l n
  refine (hf.diff.scale (hr.const_sub 1)).congr (.of_forall fun i => .of_forall fun v => ?_)
  simp only [rate, smul_eq_mul]
  field_simp
  ring

end HasRescaledLimit

/-! ## The atom estimates -/

open Cometric

/-- Variation at the center, pushed by the normalizing frame. -/
private def ControlledInFrame (l : Ultrafilter I) (h : I → E →L[ℝ] E)
    (q : I → E → Cometric E) : Prop :=
  HasSmoothLimit l (fun i v => push (h i) (q i v - q i 0)) 0

namespace ControlledInFrame

variable {h : I → E →L[ℝ] E} {q q' : I → E → Cometric E}

private lemma congr (hq : ControlledInFrame l h q)
    (he : ∀ᶠ i in (l : Filter I), q i =ᶠ[𝓝 0] q' i) :
    ControlledInFrame l h q' := by
  apply HasSmoothLimit.congr hq
  filter_upwards [he] with i hi
  filter_upwards [hi] with v hv
  rw [hv, hi.eq_of_nhds]

private lemma add (hq : ControlledInFrame l h q) (hr : ControlledInFrame l h q') :
    ControlledInFrame l h (fun i v => q i v + q' i v) := by
  unfold ControlledInFrame
  simpa only [add_sub_add_comm (q _ _) (q' _ _), push_add, add_zero] using HasSmoothLimit.add hq hr

private lemma of_rescaledLimit {q₀} (hq : HasRescaledLimit l n 2 q q₀)
    (hh : ∃ H, Tendsto (fun i => rate (n i) • h i) l (𝓝 H)) :
    ControlledInFrame l h q := by
  obtain ⟨_, hh⟩ := hh
  have h' := ((HasSmoothLimit.const hh).pair hq.diff).map _ (SmoothAt.of_contDiff contDiff_push)
  simpa only [ControlledInFrame, push_smul, smul_push, inv_smul_smul₀ (pow_ne_zero _ (rate_pos _).ne'),
    push_zero] using h'

private lemma backgroundTerm [FiniteDimensional ℝ E]
    {q₀} {d : I → E → ℝ} {d₀} (hq : HasRescaledLimit l n 2 q q₀) (hd : HasRescaledLimit l n 3 d d₀)
    (hd' : ∀ᶠ i in (l : Filter I), 0 ≤ d i 0)
    (hh : ∃ H, Tendsto (fun i => rate (n i) • h i) l (𝓝 H)) :
    ControlledInFrame l h (fun i v => CometricFamily.backgroundTerm (q i v) (d i v) (n i) 1) := by
  -- Normalize the denominator by its (possibly growing) value at v = 0.
  let r i := (1 + n i * d i 0)⁻¹
  obtain ⟨_, hr⟩ : ∃ c, Tendsto r l (𝓝 c) := HasRescaledLimit.compact (by
    filter_upwards [hd'] with i hi
    exact ⟨by unfold r; positivity, inv_le_one_of_one_le₀
      (le_add_of_nonneg_right (by positivity))⟩)
  have hc := ((HasRescaledLimit.const hr).pair hd.amplify).map
    (fun z => (z.1 / (1 + z.1 * z.2)) ^ 2)
    ((smoothAt_fst.div (smoothAt_const.add (smoothAt_fst.mul smoothAt_snd)) (by simp)).pow _)
  refine (of_rescaledLimit ((hc.pair hq).map (fun z => z.1 • z.2) (smoothAt_fst.smul smoothAt_snd)) hh).congr ?_
  filter_upwards [hd'] with i hi
  refine .of_forall fun v => ?_
  have hr0 : 0 < r i := by unfold r; positivity
  have he : 1 + r i * (n i * (d i v - d i 0)) = r i * (1 + n i * d i v) := by
    unfold r
    field_simp
    ring
  dsimp only
  rw [he, ← div_div, div_self hr0.ne', div_pow, one_pow]
  rfl

/-- A large atom is also fine if rank one, with converging direction
(after rate scaling) and the remaining scalar coefficient slow. -/
private lemma rank_one (w : I → E) {a : I → E → ℝ} {c} (ha : HasRescaledLimit l n 2 a c)
    (hw : ∃ u, Tendsto (fun i => rate (n i) • h i (w i)) l (𝓝 u)) :
    ControlledInFrame l h (fun i v => a i v • rankOne (w i)) := by
  obtain ⟨_, hw⟩ := hw
  have hc := (HasSmoothLimit.const (E := E) hw).map rankOne (SmoothAt.of_contDiff contDiff_rankOne)
  have h' := (ha.diff.pair hc).map (fun z => z.1 • z.2) (smoothAt_fst.smul smoothAt_snd)
  rw [zero_smul] at h'
  refine h'.congr (.of_forall fun i => .of_forall fun v => ?_)
  rw [rankOne_smul, smul_smul, smul_eq_mul, mul_right_comm,
    inv_mul_cancel₀ (pow_ne_zero _ (rate_pos _).ne'), one_mul, ← sub_smul,
    push_smul, push_rankOne]

private lemma exponentialTerm [FiniteDimensional ℝ E] (w : E)
    {a b : I → E → ℝ} {a₀ b₀} (ha : HasRescaledLimit l n 2 a a₀) (hb : HasRescaledLimit l n 3 b b₀)
    (hw : ∃ u, Tendsto
      (fun i => (rate (n i) * Real.exp (n i * b i 0)) • h i w) l (𝓝 u))
    (hh : ∃ H, Tendsto (fun i => rate (n i) • h i) l (𝓝 H)) :
    ControlledInFrame l h (fun i v => CometricFamily.exponentialTerm w (a i v) (b i v) (n i) 1) := by
  -- Factor half the center exponential into each vector of the square.
  have hc := (hb.amplify.pair ha).map (fun z => Real.exp (2 * z.1) * z.2)
    (((SmoothAt.of_contDiff Real.contDiff_exp).comp (smoothAt_const.mul smoothAt_fst)).mul smoothAt_snd)
  have hp := rank_one (h := h) (fun i => Real.exp (n i * b i 0) • w) hc (by
    simpa only [map_smul, smul_smul] using hw)
  have hm := of_rescaledLimit (ha.map (fun t => -t • rankOne w) (smoothAt_id.neg.smul smoothAt_const)) hh
  refine (hp.add hm).congr (.of_forall fun i => .of_forall fun v => ?_)
  dsimp only
  rw [rankOne_smul, smul_smul, ← add_smul, CometricFamily.exponentialTerm, mul_right_comm, sq,
    ← Real.exp_add (n i * b i 0), ← Real.exp_add, sub_mul, one_mul, ← sub_eq_add_neg]
  ring_nf

end ControlledInFrame

/-! ## Normalized convergence -/

variable [FiniteDimensional ℝ E]
  {V : Submodule ℝ E} {s : FamilyField E} {x : E} {p : Prop}
  {y : I → E} {g : Gram E}

namespace MovingFrame

/-- The full cometric at the centers dominates each exponential term. This gives frame
estimates by induction on the local decomposition. -/
private lemma controlled (f : MovingFrame l V s n y g) {r : FamilyField E}
    (hr : LocalDecomposition V r x p) {z : I → E → E} (hz : HasRescaledLimit l n 3 z x)
    (hle : ∀ᶠ i in (l : Filter I), ∀ u : E →L[ℝ] ℝ,
      u (r (z i 0) (n i) 1 u) ≤ u (s (y i) (n i) 1 u)) :
    ControlledInFrame l f.h (fun i v => r (z i v) (n i) 1) := by
  induction hr with
  | backgroundTerm sq sd _ _ _ pd =>
    exact ControlledInFrame.backgroundTerm (hz.drop.map _ sq) (hz.map _ sd) (hz.center.eventually pd) f.converges_rescaled_frame
  | exponentialTerm _ sa sb _ _ pa =>
    exact ControlledInFrame.exponentialTerm _ (hz.drop.map _ sa) (hz.map _ sb)
      (f.converges_exponential_direction _ (hz.drop.map _ sa).center pa hle) f.converges_rescaled_frame
  | add hr₁ hr₂ ih₁ ih₂ =>
    refine ControlledInFrame.add (ih₁ hz ?_) (ih₂ hz ?_)
    · filter_upwards [hle, hz.center.eventually hr₂.eventually] with i hi hr u
      apply le_trans _ (hi u)
      simp only [Pi.add_apply, add_apply, map_add]
      exact le_add_of_nonneg_right ((hr.positiveSemidefinite (n i) zero_le_one).nonneg u)
    · filter_upwards [hle, hz.center.eventually hr₁.eventually] with i hi hr u
      apply le_trans _ (hi u)
      simp only [Pi.add_apply, add_apply, map_add]
      exact le_add_of_nonneg_left ((hr.positiveSemidefinite (n i) zero_le_one).nonneg u)
  | transfer _ he _ ih =>
    apply ControlledInFrame.congr (ih hz (by
      filter_upwards [hle, hz.center.eventually he] with i hi h
      rwa [← h]))
    filter_upwards [hz.hasSmoothLimit.eventually he] with i hi
    filter_upwards [hi] with v hv
    rw [hv]

/-- Coordinates giving the normalized blow-up. -/
private def rescaledCoordinates (f : MovingFrame l V s n y g) (i : I) (v : E) : E :=
  y i + rate (n i) ^ 3 • (f.h i).inverse v

private lemma convergence (f : MovingFrame l V s n y g) (ht : LocalDecomposition V s x p)
    (hy : Tendsto y l (𝓝 x)) :
    HasSmoothLimit l (fun i v => Cometric.push (f.h i) (s (f.rescaledCoordinates i v) (n i) 1)) g.inverse := by
  let z i v := y i + rate (n i) ^ 3 • f.transverseInverse i v
  have hz : HasRescaledLimit l n 3 z x := by
    obtain ⟨_, he⟩ := f.converges_transverseInverse
    refine ⟨by simpa [z], ?_⟩
    simpa [z, inv_smul_smul₀ (pow_ne_zero _ (rate_pos _).ne')] using
      ((HasSmoothLimit.const (E := E) he).pair HasSmoothLimit.id).map (fun p => p.1 p.2) (smoothAt_fst.clm_apply smoothAt_snd)
  have h := f.controlled ht hz (.of_forall fun i u => by simp [z])
  have ha := HasSmoothLimit.add h (HasSmoothLimit.const (tendsto_const_nhds (x := g.inverse)))
  rw [zero_add] at ha
  apply ha.congr
  -- Vertical invariance lets us use `z` instead of `zoom`.
  filter_upwards [f.push, hy.eventually ht.eventually] with i hi ht'
  have hc : Tendsto (fun v => (z i v, f.rescaledCoordinates i v)) (𝓝 0) (𝓝 (y i, y i)) := by
    have hc' : Continuous (fun v => (z i v, f.rescaledCoordinates i v)) := by unfold z rescaledCoordinates; fun_prop
    simpa [z, rescaledCoordinates] using hc'.tendsto 0
  filter_upwards [hc.eventually ht'.constantAlong] with v hv
  have he : s (f.rescaledCoordinates i v) = s (z i v) := hv (by
    simpa only [rescaledCoordinates, z, add_sub_add_left_eq_sub, ← smul_sub] using
      V.smul_mem (rate (n i) ^ 3) (f.inverse_sub_mem i v))
  rw [he, push_sub, show z i 0 = y i by simp [z], hi, sub_add_cancel]

end MovingFrame

/-! ## Passing to the scalar curvature -/

private lemma continuousAt_scalarCurvature {P : Type} [TopologicalSpace P] [Space P]
    (K : P → Riemannian E) (p : P)
    (hs : SmoothAt ⊤ (fun z : P × E => K z.1 z.2) (p, 0)) (hg : IsGram (K p 0))
    (hsym : ∀ p v u w, K p v u w = K p v w u) :
    ContinuousAt (fun p => (K p).scalar 0) p := by
  have hr : Riemannian.MetricFamilyAt ⊤ K p 0 := by
    unfold Riemannian.MetricFamilyAt Riemannian.MetricFamilyWithin
    rw [tangentBundle_self]
    exact Bundle.smoothFiberMetricWithin_of_symm hs hg (.of_forall fun _ => hsym _ _)
  exact (hr.smoothAt_scalarFam ⊤).continuousAt.tendsto.comp
    (tendsto_id.prodMk_nhds tendsto_const_nhds)

private lemma HasSmoothLimit.scalar {k : I → Riemannian E} (hn : HasSmoothLimit l k g) (hg : IsGram g)
    (hra : ∀ᶠ i in (l : Filter I), (k i).SmoothMetricAt 2 0) :
    ∃ c, Tendsto (fun i => (k i).scalar 0) l (𝓝 c) := by
  obtain ⟨h, hs, rfl, he⟩ := hn
  -- Symmetrize the representative without affecting the germs we care about.
  let avg (g : Gram E) := (2 : ℝ)⁻¹ • (g + g.flip)
  have ha {g : Gram E} (hg : IsGram g) : avg g = g := by
    ext u v
    simp [avg, hg.symm u v]
    ring
  let K (p : FilterLimit (l : Filter I)) : Riemannian E := fun v => avg (h (p, v))
  have hr : ContinuousAt (fun p => (K p).scalar 0) .limitPoint := by
    refine continuousAt_scalarCurvature K _ ?_ ?_ ?_
    · change SmoothAt ⊤ (fun z => (2 : ℝ)⁻¹ • (h z + (h z).flip)) _
      exact smoothAt_const.smul (hs.add hs.clm_flip)
    · change IsGram (avg _)
      rwa [ha hg]
    · intro p v u w; simp [K, avg, add_comm]
  have hc : Tendsto (fun i => (K (.at i)).scalar 0) l (𝓝 ((K .limitPoint).scalar 0)) :=
    hr.tendsto.comp FilterLimit.tendsto_at
  refine ⟨_, hc.congr' ?_⟩
  filter_upwards [he, hra] with i hi hr
  have hg' := hr.eventually_isGram
  rw [nhdsWithin_univ] at hg'
  apply Riemannian.scalar_congr
  filter_upwards [hi, hg'] with v hv hg
  exact (congrArg avg hv).trans (ha hg)

private def MovingFrame.rescaledMetric (f : MovingFrame l V s n y g) (i : I) : Riemannian E :=
  fun v => (Cometric.push (f.h i) (s (f.rescaledCoordinates i v) (n i) 1)).metric

private lemma MovingFrame.scalar_rescaledMetric (f : MovingFrame l V s n y g) (i : I)
    (hra : (s.metric (n i)).SmoothMetricAt 2 (y i)) (hi : (f.h i).IsInvertible) :
    (f.rescaledMetric i).SmoothMetricAt 2 0 ∧ (f.rescaledMetric i).scalar 0 =
      rate (n i) ^ 6 * (s.metric (n i)).scalar (y i) := by
  let r := rate (n i)
  have hr : 0 < r := rate_pos _
  have hz : f.rescaledCoordinates i 0 = y i := by simp [rescaledCoordinates]
  have hd (v) : diff (f.rescaledCoordinates i) v = r ^ 3 • (f.h i).inverse := by
    rw [diff_selfModel]
    exact (((f.h i).inverse.hasFDerivAt.const_smul (r ^ 3)).const_add (y i)).fderiv
  have hinv : (diff (f.rescaledCoordinates i) 0).IsInvertible := by
    rw [hd]
    apply IsInvertible.of_inverse (g := (r ^ 3)⁻¹ • f.h i) <;>
      ext <;> simp [hi, pow_ne_zero _ hr.ne']
  have hs : SmoothAt 3 (f.rescaledCoordinates i) 0 :=
    smoothAt_const.add (smoothAt_const.smul (smoothAt_id.clm _))
  have he : f.rescaledMetric i = (r ^ 6)⁻¹ • (s.metric (n i)).pull (f.rescaledCoordinates i) := by
    funext v
    unfold rescaledMetric
    rw [metric_push _ hi]
    let g' := s.metric (n i) (f.rescaledCoordinates i v)
    change g'.pull (f.h i).inverse = (r ^ 6)⁻¹ • g'.pull (diff (f.rescaledCoordinates i) v)
    rw [hd]
    ext
    simp
    field_simp
  rw [he]
  rw [← hz] at hra
  have hp := hra.pullRiem hs hinv.injective
  have hc : 0 < (r ^ 6)⁻¹ := by positivity
  refine ⟨hp.smul smoothWithin_const hc, ?_⟩
  rw [Riemannian.scalar_smul hp hc, Riemannian.scalar_pull hs hinv hra, hz, div_inv_eq_mul, mul_comm]

/-- A local decomposition and initial positivity give a polynomial bound on scalar
curvature, expressed as an ultrafilter limit. -/
public lemma LocalDecomposition.scalar_limit (ht : LocalDecomposition V s x p)
    (hh : InitiallyPositive (s x))
    (hy : Tendsto y l (𝓝 x)) (n : I → ℕ) :
    ∃ c, Tendsto (fun i => rate (n i) ^ 6 * (s.metric (n i)).scalar (y i)) l (𝓝 c) := by
  have hg := hh.pos_zero.metric
  obtain ⟨f⟩ := ht.exists_frame hh n hy hg
  have hmetric := (f.convergence ht hy).map Cometric.metric
    (smoothAt_id.clm_inverse hg.pos_inverse.isInvertible)
  rw [hg.metric_inverse] at hmetric
  have he : ∀ᶠ i in (l : Filter I), (f.rescaledMetric i).SmoothMetricAt 2 0 ∧
      (f.rescaledMetric i).scalar 0 = rate (n i) ^ 6 * (s.metric (n i)).scalar (y i) := by
    filter_upwards [f.iso, hy.eventually ht.eventually, hy.eventually (ht.eventually_initiallyPositive hh)]
      with i hi ht hh
    exact f.scalar_rescaledMetric i ((ht.regularAt hh _).of_le le_top) hi.isInvertible
  obtain ⟨c, hc⟩ := HasSmoothLimit.scalar (k := f.rescaledMetric) hmetric hg (he.mono fun _ h => h.1)
  exact ⟨c, hc.congr' (he.mono fun _ h => h.2)⟩

end Yamabe.MetricCollapse

end

end OAI

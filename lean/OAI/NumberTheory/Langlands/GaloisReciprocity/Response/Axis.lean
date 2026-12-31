module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.ForwardAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Compress
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Profile
import OAI.Probability.Langlands.AxialHermitianDirections
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles

/-!
# The response on its own axis

Frame re-basing on a covariance scaling line. The scalar profile of
a probe, independent of the chosen unit vector. Criterion for
calibration from axial velocity tests.
-/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped InnerProductSpace
open OAI.Probability.Langlands.Cov

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Response

open Probability.Langlands

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [MetricSpace X] {p : X}

/-- Covariance scaling in an auxiliary direction. -/
def ax (e : Vec ι) (t : ℝ) : Point ι := Cov.exp (t • Herm.square e)

@[simp] lemma ax_zero (e : Vec ι) : ax e 0 = 1 := by rw [ax, zero_smul, Cov.exp_zero]

lemma ax_frame_star (e : Vec ι) (t) : star (ax e t).frame = (ax e t).frame := by
  apply Units.ext
  change star (ax e t).frame.val = _
  rw [Point.coe_frame]
  exact Point.conjTranspose_val _

lemma ax_add (e : Vec ι) (t u) :
    ax e (t + u) = (ax e t).frame • ax e u := by
  simpa only [ax, pow, Cov.log_exp] using
    (frame_pow_smul_pow (Cov.exp (Herm.square e)) t u).symm

lemma dist_ax {e : Vec ι} (he : ‖e‖ = 1) (t u) :
    dist (ax e t) (ax e u) = |t - u| := by
  simpa only [ax, pow, Cov.log_exp, Herm.norm_square, he, _root_.one_pow, mul_one] using
    dist_pow (Cov.exp (Herm.square e)) t u

/-- Re-based probe wire. -/
def moveAx (e : Vec ι) (t : ℝ) : Vec ι →ₗ[ℂ] Vec ι :=
  ev (ax e t).frame

lemma moveAx_self {e : Vec ι} (he : ‖e‖ = 1) (t) :
    moveAx e t e = Real.exp t • e :=
  ev_exp_square_frame_self he t

lemma moveAx_orth {e x : Vec ι} (he : ‖e‖ = 1) (h : ⟪e, x⟫_ℂ = 0) (t) :
    moveAx e t x = x :=
  ev_exp_square_frame_orth he h t

lemma moveAx_ne (e : Vec ι) (t) {x : Vec ι} (hx : x ≠ 0) :
    moveAx e t x ≠ 0 :=
  (map_ne_zero_iff _ (ev_injective _)).mpr hx

lemma unit_ne {E : Type} [NormedAddCommGroup E] {x : E} (h : ‖x‖ = 1) : x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)

omit [DecidableEq ι] in
lemma unit_exp (x : Vec ι) (h : x ≠ 0) :
    ∃ (e : Vec ι) (t : ℝ), ‖e‖ = 1 ∧ x = Real.exp t • e := by
  refine ⟨‖x‖⁻¹ • x, Real.log ‖x‖, by simp [norm_smul, h], ?_⟩
  rw [Real.exp_log (norm_pos_iff.mpr h), smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]

namespace Graph

variable {b : Bath ι p} {M : Type} [AddCommGroup M] [Module ℂ M] (g : Graph b M) (v : M)
  {x e : Vec ι}

/-- Cost increment of a graph line on a scaling axis. -/
def stroke (x e : Vec ι) (t : ℝ) : ℝ :=
  (g.line v x).busemann p (b.pt (ax e t))

variable [CAT0 X]

omit [CAT0 X] in
lemma stroke_zero (x e) : g.stroke v x e 0 = 0 := by
  rw [stroke, ax_zero, b.pt_one, Tits.busemann_self]

lemma stroke_rebase (hx : x ≠ 0) (e) (t u) :
    g.stroke v x e u - g.stroke v x e t = g.stroke v (moveAx e t x) e (u - t) := by
  have h := g.line_frame_cost v hx (ax e t).frame 1 (ax e (u - t))
  rw [Point.frame_smul_one, ← ax_add, add_sub_cancel, ax_frame_star, b.pt_one] at h
  rw [stroke, stroke, Tits.busemann_sub, h]
  rfl

lemma stroke_abs (hx : x ≠ 0) (he : ‖e‖ = 1) (t u) :
    |g.stroke v x e u - g.stroke v x e t| ≤ |u - t| := by
  rw [stroke, stroke, Tits.busemann_sub]
  apply (Tits.abs_busemann ..).trans
  rw [b.dist_pt, dist_ax he, g.line_dist0 v hx, mul_one, abs_sub_comm]

lemma continuous_stroke (hx : x ≠ 0) (he : ‖e‖ = 1) : Continuous (g.stroke v x e) :=
  (LipschitzWith.of_dist_le_mul (K := 1) (fun u t ↦ by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    exact g.stroke_abs v hx he t u)).continuous

lemma stroke_derive_l (hx : x ≠ 0) (e) (t) :
    HasDerivWithinAt (g.stroke v x e)
      (b.probeV (g.line v (moveAx e t x)) (Herm.square e))
      (Iic t) t := by
  have ht : Tendsto (fun u ↦ t - u) (𝓝[<] t) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, by filter_upwards [self_mem_nhdsWithin] with u h; exact sub_pos.mpr (show u < t from h)⟩
    simpa using (tendsto_const_nhds (x := t)).sub (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Iio t) (tendsto_id : Tendsto _ (𝓝 t) (𝓝 t)))
  rw [hasDerivWithinAt_iff_tendsto_slope, Iic_sdiff_right]
  refine ((Tits.tendsto_tpair _ (b.plus _) p).comp ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : u < t)
  rw [Function.comp_apply, slope_def_field, g.stroke_rebase v hx e t u,
    b.ray_plus _ (sub_nonneg.mpr hu.le), neg_sub,
    show t - u = -(u - t) from (neg_sub ..).symm, neg_div_neg_eq]
  rfl

lemma stroke_derive_r (hx : x ≠ 0) (e) (t) :
    HasDerivWithinAt (g.stroke v x e)
      (-b.probeV (g.line v (moveAx e t x)) (-Herm.square e))
      (Ici t) t := by
  have ht : Tendsto (fun u ↦ u - t) (𝓝[>] t) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, by filter_upwards [self_mem_nhdsWithin] with u h; exact sub_pos.mpr (show t < u from h)⟩
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi t) (tendsto_id : Tendsto _ (𝓝 t) (𝓝 t))).sub (tendsto_const_nhds (x := t))
  rw [hasDerivWithinAt_iff_tendsto_slope, show Ici t \ {t} = Ioi t from
    Iic_sdiff_right (α := ℝᵒᵈ)]
  refine ((Tits.tendsto_tpair _ (b.plus _) p).comp ht).neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : t < u)
  rw [Function.comp_apply, slope_def_field, g.stroke_rebase v hx e t u,
    b.ray_plus _ (sub_nonneg.mpr hu.le), neg_smul_neg, neg_div, neg_neg]
  rfl

omit [CAT0 X] in
lemma stroke_unit (he : ‖e‖ = 1) (hx : ‖x‖ = 1) :
    g.stroke v x x = g.stroke v e e := by
  obtain ⟨U, hU, rfl⟩ := exists_rotate (he.trans hx.symm)
  funext t
  have h := g.line_frame_cost v (unit_ne hx) U 1 (Cov.exp (t • Herm.square e))
  rw [hU, rotate_square hU, star_of_fix_one hU, inv_ev, b.pt_one] at h
  exact h

omit [CAT0 X] in
lemma response_unit_eq (he : ‖e‖ = 1) (hx : ‖x‖ = 1) :
    g.response v e = g.response v x := by
  funext t
  exact congrArg (· - t) (congrFun (g.stroke_unit v hx he) t)

open Classical in
/-- Intrinsic scalar profile (dummy if dimension zero). -/
def radial : Profile :=
  if h : ∃ e : Vec ι, ‖e‖ = 1 then
    { f := g.stroke v h.choose h.choose
      continuous := g.continuous_stroke v (unit_ne h.choose_spec) h.choose_spec
      anti := by
        intro s t hst
        have hb := g.stroke_abs v (unit_ne h.choose_spec) h.choose_spec s t
        rw [abs_of_nonneg (sub_nonneg.mpr hst)] at hb
        dsimp
        linarith [(abs_le.mp hb).2] }
  else ⟨id, continuous_id, by intro _ _ _; simp⟩

lemma radial_eq (he : ‖e‖ = 1) : (g.radial v).f = g.stroke v e e := by
  have h : ∃ e : Vec ι, ‖e‖ = 1 := ⟨e, he⟩
  rw [radial, dite_eq_left h]
  exact g.stroke_unit v he h.choose_spec

lemma radial_trace (he : ‖e‖ = 1) (h : g.TraceGoal v e) : (g.radial v).Trace := by
  intro t s ht hts
  have eq : 1 / (2 * variance t) = Real.exp (-2 * t) / 2 := by
    rw [variance, neg_mul, Real.exp_neg, div_mul_eq_div_div_swap, one_div]
  rw [eq, g.radial_eq v he]
  exact h ht hts

lemma radial_derive_l (he : ‖e‖ = 1) (t) :
    HasDerivWithinAt (g.radial v).f
      (b.probeV (g.line v (Real.exp t • e)) (Herm.square e))
      (Iic t) t := by
  rw [g.radial_eq v he, ← moveAx_self he]
  exact g.stroke_derive_l v (unit_ne he) e t

lemma radial_derive_r (he : ‖e‖ = 1) (t) :
    HasDerivWithinAt (g.radial v).f
      (-b.probeV (g.line v (Real.exp t • e)) (-Herm.square e))
      (Ici t) t := by
  rw [g.radial_eq v he, ← moveAx_self he]
  exact g.stroke_derive_r v (unit_ne he) e t

lemma radial_sharp (he : ‖e‖ = 1)
    (h : ∀ c : ℝ, 0 < c → b.probeV (g.line v (c • e)) (Herm.square e) =
      c ^ 2 / (1 + c ^ 2)) : (g.radial v).Sharp := by
  refine Profile.sharp_of_deriv fun t ↦ ?_
  rw [← sq_exp, ← h _ (Real.exp_pos _)]
  exact g.radial_derive_l v he t

lemma sharp_of_calibrated (he : ‖e‖ = 1) (h : g.Calibrated v) :
    (g.radial v).Sharp := by
  refine g.radial_sharp v he (fun c hc ↦ ?_)
  rw [Bath.probeV, h (smul_ne_zero hc.ne' (unit_ne he)), norm_smul, Real.norm_of_nonneg hc.le,
    Herm.square_smul_real, real_inner_smul_left, real_inner_self_eq_norm_sq, Herm.norm_square, he]
  simp

lemma calibrated_of_sharp (h : (g.radial v).Sharp) : g.Calibrated v := by
  intro x hx H
  obtain ⟨e, t, he, rfl⟩ := unit_exp x hx
  have hl := (uniqueDiffWithinAt_Iic t).eq_deriv _ (g.radial_derive_l v he t)
    (h.deriv t).hasDerivWithinAt
  have hr := (uniqueDiffWithinAt_Ici t).eq_deriv _ (g.radial_derive_r v he t)
    (h.deriv t).hasDerivWithinAt
  rw [← Bath.probeV, g.probeV_compress v he (Real.exp_ne_zero _), norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le, he, mul_one,
    Herm.square_smul_real, real_inner_smul_left, sq_exp]
  rcases le_total 0 ⟪Herm.square e, H⟫_ℝ with hp|hn
  · rw [Bath.probeV_smul _ _ hp, hl]; ring
  · rw [← neg_smul_neg ⟪Herm.square e, H⟫_ℝ, Bath.probeV_smul _ _ (neg_nonneg.mpr hn),
      neg_mul, ← mul_neg, hr]
    ring

end Graph

lemma orth_sum_sq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y : E} (h : ⟪x, y⟫_ℂ = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ), h]
  simp

section Stroke

variable {e : Vec ι}

lemma moveAx_zero (e x : Vec ι) : moveAx e 0 x = x := by
  rw [moveAx, ax_zero, Point.frame_one, ev_one]
  rfl

lemma inner_moveAx (he : ‖e‖ = 1) (t) (x) :
    ⟪e, moveAx e t x⟫_ℂ = (Real.exp t : ℂ) * ⟪e, x⟫_ℂ := by
  rw [moveAx, ax, ev_exp_square_frame_apply he, inner_add_right, ← Complex.coe_smul,
    inner_smul_right, inner_smul_right, inner_self_eq_one_of_norm_eq_one he]
  push_cast; ring

private lemma norm_moveAx (he : ‖e‖ = 1) (t) (x) :
    ‖moveAx e t x‖ ^ 2 = ‖x - ⟪e, x⟫_ℂ • e‖ ^ 2 + variance t * ‖⟪e, x⟫_ℂ‖ ^ 2 := by
  let y := x - ⟪e, x⟫_ℂ • e
  have hy : ⟪e, y⟫_ℂ = 0 := by
    unfold y
    rw [inner_sub_right, inner_smul_right,
      inner_self_eq_one_of_norm_eq_one he, mul_one, sub_self]
  have eq : x = y + ⟪e, x⟫_ℂ • e := (sub_add_cancel ..).symm
  have hm : moveAx e t x = y + ⟪e, x⟫_ℂ • Real.exp t • e := by
    conv_lhs => rw [eq]
    rw [map_add, moveAx_orth he hy, map_smul, moveAx_self he]
  have ho : ⟪y, ⟪e, x⟫_ℂ • Real.exp t • e⟫_ℂ = 0 := by
    rw [inner_smul_right, ← Complex.coe_smul, inner_smul_right, inner_eq_zero_symm.mpr hy,
      mul_zero, mul_zero]
  rw [hm, orth_sum_sq ho, norm_smul, norm_smul, he,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_one, mul_pow, sq_exp, mul_comm _ (variance t)]

namespace Graph

variable {b : Bath ι p} {M : Type} [AddCommGroup M] [Module ℂ M] (g : Graph b M) (v : M)
    [CAT0 X] {x : Vec ι}

/-- Compression computes the cost derivative on any axis. -/
private lemma axial_derive (y : Vec ι) (hy : y ≠ 0) (e : Vec ι) :
    ∃ d, HasDerivWithinAt (g.radial v).f d (Iic (scale (‖y‖ ^ 2))) (scale (‖y‖ ^ 2)) ∧
      b.probeV (g.line v y) (Herm.square e) = d * (‖⟪e, y⟫_ℂ‖ ^ 2 / ‖y‖ ^ 2) := by
  obtain ⟨f, s, hf, rfl⟩ := unit_exp y hy
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hf, mul_one, sq_exp, scale_variance]
  refine ⟨_, g.radial_derive_l v hf s, ?_⟩
  have hp : ‖⟪e, Real.exp s • f⟫_ℂ‖ ^ 2 = variance s * ‖⟪f, e⟫_ℂ‖ ^ 2 := by
    rw [← Complex.coe_smul, inner_smul_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, sq_exp, norm_inner_symm]
  rw [g.probeV_compress v hf (Real.exp_ne_zero _), Herm.inner_square_square,
    Bath.probeV_smul _ _ (sq_nonneg _), hp,
    mul_div_cancel_left₀ _ (variance_pos _).ne', mul_comm]

lemma stroke_cost (hx : x ≠ 0) (he : ‖e‖ = 1) (s) :
    g.stroke v x e s =
      (g.radial v).cost (‖moveAx e s x‖ ^ 2) - (g.radial v).cost (‖x‖ ^ 2) := by
  let A := ‖x - ⟪e, x⟫_ℂ • e‖ ^ 2
  let B := ‖⟪e, x⟫_ℂ‖ ^ 2
  have eq (t) : A + variance t * B = ‖moveAx e t x‖ ^ 2 := (norm_moveAx he t x).symm
  have hpos (t) : 0 < A + variance t * B := by
    rw [eq]
    exact pow_pos (norm_pos_iff.mpr (moveAx_ne _ _ hx)) _
  have hc : Continuous (fun t ↦ (g.radial v).cost (A + variance t * B)) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (Profile.continuousAt_cost _ (hpos t)).comp' (f := fun t ↦ A + variance t * B)
        (by unfold variance; fun_prop)
  suffices g.stroke v x e s - g.stroke v x e 0 =
      (g.radial v).cost (A + variance s * B) - (g.radial v).cost (A + variance 0 * B) by
    rw [stroke_zero, sub_zero, eq, eq, moveAx_zero] at this
    exact this
  refine incr_eq (g.continuous_stroke v hx he) hc (fun t ↦ ?_) ..
  obtain ⟨d, hd, hp⟩ := g.axial_derive v _ (moveAx_ne e t hx) e
  rw [← eq] at hd hp
  rw [inner_moveAx he, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_pow, sq_exp] at hp
  refine ⟨_, g.stroke_derive_l v hx e t, ?_⟩
  rw [hp]
  exact Profile.cost_deriv _ (sq_nonneg _) hpos hd

lemma stroke_orth (hx : x ≠ 0) (he : ‖e‖ = 1) (ho : ⟪e, x⟫_ℂ = 0) (s) :
    g.stroke v x e s = 0 := by
  rw [g.stroke_cost v hx he, moveAx_orth he ho, sub_self]

end Graph
end Stroke
end OAI.NumberTheory.Langlands.GaloisReciprocity.Response

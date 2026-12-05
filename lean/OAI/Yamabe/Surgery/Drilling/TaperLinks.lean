module

public import OAI.Yamabe.Surgery.Drilling.TaperBound
public import OAI.Yamabe.Manifolds.Riemannian.Metric
public import OAI.Yamabe.TorusCap.DiskBundleGeometry.Algebra
public import OAI.Yamabe.Manifolds.TorusCharts
import OAI.Yamabe.Manifolds.TorusBasic
import OAI.Yamabe.Manifolds.ProductModel
public import OAI.Yamabe.Surgery.Drilling.TaperSmooth
public import OAI.Yamabe.Manifolds.Riemannian.Christoffel
public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Gram.Basic
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.TorusFlat
import OAI.Yamabe.Manifolds.Gram.Gram
import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import OAI.Yamabe.TorusCap.DiskBundleGeometry.TubeIdentities

namespace OAI

/-!
# Interpreting Comparison as a homothety germ
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8
noncomputable section
namespace Yamabe.Surgery.Drilling.Taper.Transport

open Yamabe.Manifolds Yamabe.TorusCap Filter Set Topology Profiles
open scoped ContDiff InnerProductSpace Yamabe.NormedInstances

local notation "P" => DiskBundle.PolarVec
local notation "A" => ℂ × CoreTorus

/-- Facts about polar coordinates used. -/
public structure Polar : Prop where
  sm : Smooth ⊤ DiskBundle.polar
  diff_eq (x) (hx : 0 < x.1) (v) : diff DiskBundle.polar x v = DiskBundle.polarTan x.1 x.2.1 v
  inv (x) (hx : 0 < x.1) : (diff DiskBundle.polar x).IsInvertible
  surjective (w : A) (hw : 0 < ‖w.1‖) : ∃ x, DiskBundle.polar x = w ∧ x.1 = ‖w.1‖

public abbrev geometry (R t : ℝ) : Riemannian (A) :=
  Solder.metric (solder R t)

-- Polar cover: lift the three angular coordinates simultaneously.

private def wrap : P → ℝ × UnitAddCircle × CoreTorus :=
  fun x ↦ (x.1, x.2.1, x.2.2.1, x.2.2.2)

private lemma wrap_smooth {n : ℕ∞} : Smooth n wrap :=
  smooth_fst.prodMk ((smooth_coe_circle.comp smooth_snd.fst).prodMk
    ((smooth_coe_circle.comp smooth_snd.snd.fst).prodMk (smooth_coe_circle.comp smooth_snd.snd.snd)))

private lemma wrap_diff (x : P) : diff wrap x = .id ℝ _ := by
  have hc (u : ℝ) : ∀ᶠ v : ℝ in 𝓝 u, coord (u : UnitAddCircle) v = v - u := by
    filter_upwards [Metric.ball_mem_nhds u (show (0:ℝ) < 1/2 by norm_num)] with v hv
    rw [coord_circle, ← AddCircle.coe_sub, circleLog_coe (by simpa [Metric.mem_ball, dist_eq_norm] using hv)]
  let z : P := (0,x.2)
  have he : (coord (wrap x) ∘ wrap) =ᶠ[𝓝 x] (fun y ↦ y-z) := by
    filter_upwards [continuousAt_snd.fst.eventually (hc x.2.1),
      continuousAt_snd.snd.fst.eventually (hc x.2.2.1),
      continuousAt_snd.snd.snd.eventually (hc x.2.2.2)] with y ha hb hc
    exact Prod.ext (sub_zero _).symm (Prod.ext ha (Prod.ext hb hc))
  have hset : leafTargetOn x univ = univ := leafTargetOn_selfModel ..
  rw [diff, diffWithin, hset, fderivWithin_univ]
  change fderiv ℝ (coord (wrap x) ∘ wrap) x = _
  rw [he.fderiv_eq, fderiv_sub_const, fderiv_fun_id]

private def cover : P → (A) := DiskBundle.polar ∘ wrap

private lemma cover_smooth (hp : Polar) : Smooth ⊤ cover := hp.sm.comp wrap_smooth

private lemma cover_diff (hp : Polar) (x : P) :
    diff cover x = diff DiskBundle.polar (wrap x) := by
  rw [cover, diff_comp ((hp.sm _).of_le le_top) (wrap_smooth x), wrap_diff]
  rfl

private lemma cover_inv (hp : Polar) {x : P} (hx : 0 < x.1) :
    (diff cover x).IsInvertible := by
  rw [cover_diff hp]
  exact hp.inv _ hx

private lemma cover_surjective (hp : Polar) (w : A) (hw : 0 < ‖w.1‖) :
    ∃ x, cover x = w ∧ x.1 = ‖w.1‖ := by
  obtain ⟨⟨r,a,b,c⟩,he,hr⟩ := hp.surjective w hw
  exact ⟨(r,circleLog a,circleLog b,circleLog c), by simpa [cover, wrap] using he, hr⟩

section

private lemma cover_radius {x : P} (hx : 0 < x.1) : ‖(cover x).1‖ = x.1 :=
  (coordinate_identities.rd_polar (wrap x)).trans (abs_of_pos hx)

private lemma cover_metric (hp : Polar) (R t : ℝ) {x : P} (hx : 0 < x.1) (u v : P) :
    (geometry R t).pull cover x u v =
      ⟪(profile R t x.1).inPolar u,(profile R t x.1).inPolar v⟫_ℝ := by
  change ⟪solder R t (cover x) (diff cover x u),solder R t (cover x) (diff cover x v)⟫_ℝ = _
  unfold solder
  rw [cover_diff hp, cover_radius hx, hp.diff_eq _ hx, hp.diff_eq _ hx]
  dsimp only [cover, Function.comp_apply]
  rw [coordinate_identities.solder_polar _ _ hx, coordinate_identities.solder_polar _ _ hx,
    ← coordinate_identities.val_rot01SO, ← coordinate_identities.val_rot01SO]
  exact LinearIsometryEquiv.inner_map_map _ _ _
end

-- Warp radial coordinate and rescale the adapted angular coordinates.
local notation "U" => ℝ × ℝ × ℝ

private def angular (z d : ℝ) : (U) →L[ℝ] (U) :=
  LinearMap.toContinuousLinearMap {
    toFun v := (z⁻¹ * (v.1 + v.2.1/2) - (d/z * v.2.1)/2,
      d/z * v.2.1, d/z * v.2.2)
    map_add' := by intros; ext <;> simp <;> ring
    map_smul' := by intros; ext <;> simp <;> ring }

private def warp (g : ℝ → ℝ) (z d : ℝ) : P → P :=
  fun x ↦ (g x.1, angular z d x.2)

variable {g : ℝ → ℝ} {z d : ℝ}

private lemma warp_smooth (hg : ContDiff ℝ ∞ g) : Smooth ⊤ (warp g z d) :=
  Smooth.of_contDiff ((hg.comp contDiff_fst).prodMk ((angular z d).contDiff.comp contDiff_snd))

private lemma warp_diff (hg : ContDiff ℝ ∞ g) (x v : P) :
    diff (warp g z d) x v = (deriv g x.1 * v.1, angular z d v.2) := by
  have hd := ((hg.differentiable (by simp) x.1).hasDerivAt.hasFDerivAt.comp (f := Prod.fst) x
    hasFDerivAt_fst).prodMk ((angular z d).hasFDerivAt.comp (f := Prod.snd) x hasFDerivAt_snd)
  have hf : diff (warp g z d) x = _ := (diff_selfModel ..).trans hd.fderiv
  rw [hf, mul_comm]
  rfl

private lemma angular_apply (v : U) :
    angular z d v = (z⁻¹ * (v.1 + v.2.1/2) - (d/z * v.2.1)/2,
      d/z * v.2.1, d/z * v.2.2) := rfl

private lemma warp_inv (hg : ContDiff ℝ ∞ g) {x : P}
    (hder : deriv g x.1 ≠ 0) (hz : z ≠ 0) (hd : d ≠ 0) :
    (diff (warp g z d) x).IsInvertible := by
  have hi : Function.Injective (diff (warp g z d) x) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    rw [warp_diff hg, angular_apply, Prod.ext_iff, Prod.ext_iff, Prod.ext_iff] at hv
    simp [hder,hz,hd] at hv
    obtain ⟨he,hf,ha,hb⟩ := hv
    simp [ha,hz] at hf
    exact Prod.ext he (Prod.ext hf (Prod.ext ha hb))
  exact ⟨(LinearEquiv.ofInjectiveEndo (diff (warp g z d) x).toLinearMap hi).toContinuousLinearEquiv, rfl⟩

private lemma match_inPolar (hg : ContDiff ℝ ∞ g) (hz : z ≠ 0)
    {b c : DiskBundle.Radial} {x : P}
    (hvol : b.vol = z * (c.vol * deriv g x.1))
    (hmer : b.mer = c.mer) (hf : b.frame = d • c.frame)
    (v : P) :
    b.inPolar v = z • c.inPolar (diff (warp g z d) x v) := by
  have he : (d/z * v.2.2.1 / 2, d/z * v.2.2.2) =
      (d/z) • (v.2.2.1 / 2, v.2.2.2) :=
    Prod.ext (mul_div_assoc ..) rfl
  simp only [DiskBundle.Radial.inPolar, warp_diff hg, angular_apply, hvol, hmer, hf, he, map_smul]
  ext i
  fin_cases i <;> simp <;> field_simp

private lemma pull_homothety (hp : Polar) (hg : ContDiff ℝ ∞ g)
    {R t t' : ℝ} {y : P} (hy : 0 < y.1) (hy' : 0 < g y.1)
    (hm : ∀ v, (profile R t y.1).inPolar v =
      z • (profile 1 t' (g y.1)).inPolar (diff (warp g z d) y v)) :
    (geometry R t).pull cover y = z^2 • (geometry 1 t').pull (cover ∘ warp g z d) y := by
  let w := warp g z d
  have hd : diff (cover ∘ w) y = diff cover (w y) ∘L diff w y :=
    diff_comp ((cover_smooth hp _).of_le le_top) ((warp_smooth hg _).of_le le_top)
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have he : (geometry 1 t').pull (cover ∘ warp g z d) y u v =
      (geometry 1 t').pull cover (w y) (diff w y u) (diff w y v) := by
    change (geometry 1 t') _ (diff (cover ∘ w) y u) (diff (cover ∘ w) y v) = _
    rw [hd]
    rfl
  rw [cover_metric hp R t hy, hm, hm, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, ← sq, smul_apply, smul_apply, he,
    cover_metric hp 1 t' (x := w y) hy']
  rfl

/-- The germ comparison certificates imply a homothety. -/
public theorem local_maps (hp : Polar) {R t t' : ℝ} {w : A}
    (hw : 0 < ‖w.1‖) (h : Comparison R t ‖w.1‖ t' z d g) :
    ∃ (x : P) (F G : P → (A)), F x = w ∧ ‖(G x).1‖ = g ‖w.1‖ ∧
      Smooth ⊤ F ∧ Smooth ⊤ G ∧ (diff F x).IsInvertible ∧ (diff G x).IsInvertible ∧
      (geometry R t).pull F =ᶠ[𝓝 x] (z^2 • (geometry 1 t').pull G) := by
  obtain ⟨x,hx,hr⟩ := cover_surjective hp w hw
  rw [← hr] at h hw ⊢
  let L := warp g z d
  have hr' : 0 < (L x).1 := h.radius.1
  have hL : Smooth ⊤ L := warp_smooth h.smooth
  refine ⟨x, cover, cover ∘ L, hx, cover_radius hr', cover_smooth hp, (cover_smooth hp).comp hL,
    cover_inv hp hw, ?_, ?_⟩
  · rw [diff_comp ((cover_smooth hp _).of_le le_top) ((hL _).of_le le_top)]
    exact (cover_inv hp hr').comp
      (warp_inv h.smooth h.deriv_pos.ne' h.scale_pos.ne' h.torus_pos.ne')
  · have hc : ContinuousAt (fun y : P ↦ g y.1) x :=
      (h.smooth.continuous.comp continuous_fst).continuousAt
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hw),
      hc.eventually (lt_mem_nhds h.radius.1),
      continuousAt_fst.eventually (comparison_profiles h)] with y hy hy' hm
    exact pull_homothety hp h.smooth hy hy'
      (match_inPolar h.smooth h.scale_pos.ne' hm.1 hm.2.1 hm.2.2)

end Yamabe.Surgery.Drilling.Taper.Transport

end
end OAI

namespace OAI

set_option autoImplicit false
noncomputable section
namespace Yamabe.Surgery.Drilling.Taper.Transport

open Yamabe.Manifolds Yamabe.TorusCap Set Filter MeasureTheory
open scoped Yamabe.NormedInstances ENNReal
set_option maxSynthPendingDepth 8

local notation "A" => ℂ × CoreTorus

public abbrev scalar (R t : ℝ) : (A) → ℝ := (geometry R t).scalar

public abbrev region : Set (A) := {w | ‖w.1‖ < 8}

public theorem measurable_region : MeasurableSet region :=
  (isOpen_lt continuous_fst.norm continuous_const).measurableSet

public abbrev standard : Riemannian (A) :=
  Solder.metric (fun _ ↦ DiskBundle.std.toContinuousLinearMap)

public abbrev jac (R t : ℝ) (w : A) : ℝ :=
  (profile R t ‖w.1‖).det ‖w.1‖

public structure Volumes : Prop where
  finite : IsLocallyFiniteMeasure standard.volumeMeasure
  integral_eq {R} (hR : 1 ≤ R) (t : ℝ) (f : (A) → ℝ) :
    (∫ w in region, f w ∂(geometry R t).volumeMeasure) =
      ∫ w in region, jac R t w * f w ∂standard.volumeMeasure

public lemma jac_eq (R t : ℝ) (w : A) :
    jac R t w = ((solder R t w) ∘L DiskBundle.std.symm).det :=
  (coordinate_identities.det_coframeMap _ _).symm

private lemma jac_pos (R t : ℝ) (w : A) : 0 < jac R t w := by
  rw [jac_eq]
  exact solder_det_pos ..

private theorem integral_estimate (hv : Volumes) {R t B : ℝ} (hR : 1 ≤ R) (hB : 0 < B)
    (f : (A) → ℝ) (hf : ∀ w, 0 ≤ f w)
    (hb : ∀ w : A, ‖w.1‖ ≤ 10 → f w * jac R t w ≤ B * Real.exp (-2*R)) :
    (∫ w in region, f w ∂(geometry R t).volumeMeasure) ≤
      ((standard.volumeMeasure.real region + 1) * B) * Real.exp (-2*R) := by
  let := hv.finite
  have hfin : standard.volumeMeasure region < ∞ :=
    lt_of_le_of_lt (measure_mono (show region ⊆ {w : A | ‖w.1‖ ≤ 8} from
      fun w h ↦ le_of_lt (show ‖w.1‖ < 8 from h))) (compact_radius 8).measure_lt_top
  rw [hv.integral_eq hR]
  apply le_trans (b := ∫ _ in region, B * Real.exp (-2*R) ∂standard.volumeMeasure)
  · apply integral_mono_of_nonneg
    · exact Eventually.of_forall fun w ↦ mul_nonneg (jac_pos R t w).le (hf w)
    · exact integrableOn_const hfin.ne
    · filter_upwards [ae_restrict_mem measurable_region] with w hw
      rw [mul_comm (jac R t w)]
      exact hb w ((le_of_lt (show ‖w.1‖ < 8 from hw)).trans (by norm_num))
  · rw [setIntegral_const, smul_eq_mul, mul_assoc (_+1)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

public theorem negative_scalar_energy_bound (hs : Scalars scalar) (hv : Volumes) :
    ∃ C : ℝ, 0 < C ∧ ∀ R, 1 ≤ R → ∀ t : ℝ,
      (∫ w in region, (max 0 (-scalar R t w)) ^ 2 ∂(geometry R t).volumeMeasure) ≤
        C * Real.exp (-2*R) := by
  obtain ⟨B,hB,hb⟩ := hs.det_cost
  refine ⟨(standard.volumeMeasure.real region + 1) * B, by positivity, ?_⟩
  intro R hR t
  refine integral_estimate hv hR hB _ (fun _ ↦ sq_nonneg _) ?_
  intro w hw
  rw [max_comm]
  exact hb R hR t w hw

public theorem initial_volume (hv : Volumes) :
    ∃ C : ℝ, 0 < C ∧ ∀ R, 1 ≤ R →
      (Solder.metric (flat R)).volumeMeasure.real region ≤ C * Real.exp (-2*R) := by
  obtain ⟨B,hB,hb⟩ := det_bound_start
  refine ⟨(standard.volumeMeasure.real region + 1) * B, by positivity, ?_⟩
  intro R hR
  have he : solder R 0 = flat R := funext fun _ ↦ solder_start hR (.inl le_rfl)
  rw [← he, ← setIntegral_one_eq_measureReal]
  refine integral_estimate hv hR hB _ (fun _ ↦ zero_le_one) ?_
  intro w hw
  rw [one_mul]
  exact hb R _ ⟨norm_nonneg _,hw⟩

end Yamabe.Surgery.Drilling.Taper.Transport

end
end OAI

namespace OAI

set_option autoImplicit false

namespace Yamabe.Surgery.Drilling.Taper.Transport

open Yamabe.Manifolds Yamabe.TorusCap
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

-- Volume ratio in the std frame.
private lemma rel_pull {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Gram F} (hg : IsGram g)
    {n : ℕ} (e : F ≃L[ℝ] (Fin n → ℝ)) (p : E ≃L[ℝ] F) (q : E →L[ℝ] F) :
    (g.pull q).relativeDensity (g.pull p) = |(q ∘L p.symm.toContinuousLinearMap).det| := by
  let f := p.symm.toContinuousLinearMap ∘L e.symm.toContinuousLinearMap
  let A := e.toContinuousLinearMap ∘L (q ∘L p.symm.toContinuousLinearMap) ∘L e.symm.toContinuousLinearMap
  have hf : Function.Bijective f := p.symm.bijective.comp e.symm.bijective
  have hp : p.toContinuousLinearMap ∘L f = e.symm.toContinuousLinearMap := by
    exact ContinuousLinearMap.ext fun _ ↦ p.apply_symm_apply _
  have hq : q ∘L f = e.symm.toContinuousLinearMap ∘L A := by
    exact ContinuousLinearMap.ext fun _ ↦ (e.symm_apply_apply _).symm
  have hd : A.det = (q ∘L p.symm.toContinuousLinearMap).det :=
    LinearMap.det_conj (q ∘L p.symm.toContinuousLinearMap).toLinearMap e.toLinearEquiv
  have hn : 0 < g.density e.symm.toContinuousLinearMap := hg.density_pos e.symm.injective
  rw [Gram.relativeDensity_eq _ _ hf, Gram.density_pull, Gram.density_pull, hp, hq, Gram.density_comp, hd]
  exact mul_div_cancel_right₀ _ hn.ne'

public lemma rel_standard (R t : ℝ) : (geometry R t).relativeDensity standard = jac R t := by
  funext w
  rw [jac_eq, ← abs_of_pos (solder_det_pos R t w)]
  exact rel_pull (IsGram.std _) (Rn.equiv 4) DiskBundle.std (solder R t w)

public lemma geometry_smooth {R : ℝ} (hR : 1 ≤ R) (n : ℕ∞) (t : ℝ) : (geometry R t).SmoothMetric n :=
  Bundle.SmoothFiberMetric.of_le (solder_good hR t).metric_one le_top

public lemma standard_smooth (n : ℕ∞) : standard.SmoothMetric n := by
  unfold standard
  apply Solder.Regular.metric_one
  intro w
  constructor
  · rw [tangentBundle_flat]
    change SmoothWithin n (fun _ : ℂ × CoreTorus ↦ DiskBundle.std.toContinuousLinearMap) Set.univ w
    exact smoothWithin_const
  · exact .of_forall fun _ ↦ ⟨DiskBundle.std,rfl⟩

public lemma polar_ok : Polar where
  sm := tube_identities.sm_polar
  diff_eq x _ v := tube_identities.diff_polar x v
  inv _ hx := ⟨(tube_identities.invLA_polar (n:=1) hx).diffEquiv, rfl⟩
  surjective w _ := ⟨(‖w.1‖,DiskBundle.arg w.1,w.2),
    Prod.ext (DiskBundle.norm_mul_toCircle_arg _) rfl, rfl⟩

end Yamabe.Surgery.Drilling.Taper.Transport

end OAI

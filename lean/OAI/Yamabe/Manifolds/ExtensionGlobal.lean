module

public import OAI.Yamabe.Manifolds.ExtensionWedge
public import OAI.Yamabe.Manifolds.Space.Smoothness
import OAI.Yamabe.Manifolds.Space.Basic
import OAI.Yamabe.Manifolds.SpaceParameters
import OAI.Yamabe.Manifolds.ExtensionSeeley

namespace OAI

/-!
# Seeley extension and space smoothness
-/

public section
noncomputable section

namespace Yamabe.Manifolds
open Set Filter Topology

variable {E F P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P]

variable {n : ℕ∞} {s : Set E} {x : E}

section
variable {u : Set P} {p : P} {f : P → E → F}

theorem ParametricOn.parametric (hf : ParametricOn n f u s) (hu : u ∈ 𝓝 p) (hs : IsOpen s)
    (hx : x ∈ s) :
    Parametric n f p x := by
  have hc (k : ℕ) (hk : (k : ℕ∞) ≤ n) :
      ContinuousOn (fun z : P × E => iteratedFDeriv ℝ k (f z.1) z.2) (u ×ˢ s) :=
    (hf.2 k hk).congr fun _ hz => (iteratedFDerivWithin_of_isOpen k hs hz.2).symm
  filter_upwards [eventually_eventually_nhds.mpr
    (prod_mem_nhds hu (hs.mem_nhds hx) : u ×ˢ s ∈ 𝓝 (p,x))]
    with z hz
  have hz' : z ∈ u ×ˢ s := mem_of_mem_nhds hz
  exact ⟨(hf.1 _ hz'.1).contDiffAt (hs.mem_nhds hz'.2),
    fun k hk => (hc k hk).continuousAt hz⟩

theorem Parametric.exists_parametricOn (hf : Parametric n f p x) :
    ∃ u ∈ 𝓝 p, ∃ s, IsOpen s ∧ x ∈ s ∧ ParametricOn n f u s := by
  obtain ⟨u,hu,v,hv,h⟩ := mem_nhds_prod_iff.mp hf
  obtain ⟨s,hsv,hs,hx⟩ := mem_nhds_iff.mp hv
  refine ⟨u,hu,s,hs,hx,fun q hq y hy => ?_,fun k hk => ?_⟩
  · exact (@h (q,y) ⟨hq,hsv hy⟩).1.contDiffWithinAt
  · have hc : ContinuousOn (fun z : P × E => iteratedFDeriv ℝ k (f z.1) z.2) (u ×ˢ s) :=
      fun z hz => ((@h z ⟨hz.1,hsv hz.2⟩).2 k hk).continuousWithinAt
    exact hc.congr fun _ hz => iteratedFDerivWithin_of_isOpen k hs hz.2

end

theorem smoothWithin_of_contDiffOn {f : E → F} (hs : IsWedgeAt s x) (hf : ContDiffOn ℝ n f s) :
    SmoothWithin n f s x := by
  obtain ⟨V,hV,hx,g,hg,he⟩ := hs.extend_contDiffOn hf
  refine (SmoothAt.of_contDiffOn hg (hV.mem_nhds hx)).smoothWithin.congr_of_eventuallyEq_of_mem ?_ hs.mem
  filter_upwards [inter_mem_nhdsWithin s (hV.mem_nhds hx)] with y hy using (he hy).symm

theorem smoothOn_iff_contDiffOn_of_wedge {f : E → F} (hs : ∀ y ∈ s, IsWedgeAt s y) :
    SmoothOn n f s ↔ ContDiffOn ℝ n f s :=
  ⟨SmoothOn.contDiffOn, fun hf y hy => smoothWithin_of_contDiffOn (hs y hy) hf⟩

theorem smoothWithin_of_parametricOn {u : Set (Param P)} {p : Param P} {f : Param P × E → F}
    (hs : IsWedgeAt s x) (hf : ParametricOn n (Function.curry f) u s) (hu : u ∈ 𝓝 p) :
    SmoothWithin n f (u ×ˢ s) (p,x) := by
  obtain ⟨V,hV,hx,g,hg,he⟩ := hf.extend_open hs
  have h : SmoothAt n (Function.uncurry g) (p,x) :=
    smoothAt_param_iff.mpr (hg.parametric hu hV hx)
  refine h.smoothWithin.congr_of_eventuallyEq_of_mem ?_ ⟨mem_of_mem_nhds hu, hs.mem⟩
  filter_upwards [self_mem_nhdsWithin,
    continuous_snd.continuousWithinAt (hV.mem_nhds hx)] with z hz hz'
  exact (he z.1 hz.1 ⟨hz.2,hz'⟩).symm

end Yamabe.Manifolds

end
end
end OAI

namespace OAI

/-!
# Global smooth-family extension from a ray

For `f : ℝ × Y → F`, smooth within `[a,∞) × Y`, the Seeley formula in the
first variable gives a smooth extension. At `(a,y)`, for a required finite
order, apply the same formula to an ambient representative. By germ locality
this gives a representative for the extension; thus no hypotheses at all
on `Y` beyond `Space`.
-/

noncomputable section

namespace Yamabe.Manifolds
open Set Filter Topology

variable {E F P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P]

variable {Y : Type*} [TopologicalSpace Y] [Space Y]
  {n : ℕ∞} {a : ℝ} {f : ℝ × Y → F}

namespace Seeley
open Space

lemma Face.reflect_parametric {D : Face E} {g : P → E → F} {p : P} {x : E}
    (hx : D.heightFunction x = 0) (hg : Parametric n g p x) :
    Parametric n (fun q => D.reflect (g q)) p x := by
  obtain ⟨u,hu,s,hs,hxs,hg'⟩ := hg.exists_parametricOn
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hs.mem_nhds hxs) (D.locality hx (hs.mem_nhds hxs)))
  have hh : D.SampleDomain s (Metric.ball x r) :=
    ⟨fun _ hy => (h hy.1).1, fun y hy b _ hb => (h hy.1).2 b hb⟩
  exact (Face.parametric_reflect hg' hs.uniqueDiffOn hh (convex_ball _ _)
    Metric.isOpen_ball.uniqueDiffOn).parametric hu Metric.isOpen_ball (Metric.mem_ball_self hr)

def point (a b t : ℝ) := b * (t - a) + a

def rayTerm (a : ℝ) (f : ℝ × Y → F) (i : Index) (z : ℝ × Y) :=
  weight i • χ (node i ^ 2 * (z.1 - a)) • f (point a (node i) z.1, z.2)

def ray (a : ℝ) (f : ℝ × Y → F) (z : ℝ × Y) :=
  if a ≤ z.1 then f z else ∑' i, rayTerm a f i z

def plane (a : ℝ) : Face (ℝ × E) where
  heightFunction := (ContinuousLinearMap.fst ℝ ℝ E).toContinuousAffineMap -
    ContinuousAffineMap.const ℝ _ a
  transverseVector := (1,0)
  deriv_heightFunction := sub_zero _

lemma plane_lift (a b t : ℝ) (x : E) :
    (plane a).lift b (t,x) = ((point a b t,x), b^2 * (t-a)) := by
  rw [Face.lift_eq, Face.sample_eq]
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · change t + ((b-1) * (t-a)) * 1 = b * (t-a) + a
    ring
  · change x + _ • (0:E) = x
    rw [smul_zero, add_zero]

lemma point_near {s : Set ℝ} (hs : s ∈ 𝓝 a) :
    ∀ᶠ t in 𝓝 a, ∀ b : ℝ, |b^2 * (t-a)| ≤ 2 → point a b t ∈ s := by
  have ht : Tendsto (fun t => t - a) (𝓝 a) (𝓝 0) := by
    simpa [ContinuousAt] using! (continuousAt_id (x := a)).sub (continuousAt_const (y := a))
  have hs' : {r | r + a ∈ s} ∈ 𝓝 (0:ℝ) :=
    (continuous_id.add continuous_const).continuousAt (by simpa)
  exact ht.eventually (small_height hs')

lemma fits_ray_face (hf : SmoothOn n f (Ici a ×ˢ univ)) (y : Y) :
    Fits n (ray a f) univ (a,y) := by
  rw [fits_into_norm_iff (mem_univ _)]
  intro k hk
  obtain ⟨g,hg,he⟩ := (hf.fits (x := (a,y)) ⟨show a ≤ a from le_rfl,trivial⟩).chart k hk
  change parameters (ℝ × Y) → ℝ × ambient Y → F at g
  refine ⟨fun p => (plane a).reflect (g p), Face.reflect_parametric (sub_self _) hg, ?_⟩
  obtain ⟨w,hw,hw'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  obtain ⟨s,hs,u,hu,h⟩ := mem_nhds_prod_iff.mp hw
  rw [nhdsWithin_univ]
  filter_upwards [prod_mem_nhds hs hu, continuous_fst.continuousAt (point_near hs)]
    with z hz hz'
  have agree (t) (ht : t ∈ s) (ht' : a ≤ t) :
      g (parameter z) (t, embedding y z.2) = f (t,z.2) :=
    @hw' (t,z.2) ⟨h ⟨ht,hz.2⟩,ht',trivial⟩
  change (plane a).reflect (g (parameter z)) (z.1, embedding y z.2) = ray a f z
  have eq : (0 ≤ (plane a).heightFunction (z.1, embedding y z.2)) ↔ a ≤ z.1 := sub_nonneg
  simp only [Face.reflect, ray, eq]
  split
  next hz₁ => exact agree z.1 hz.1 hz₁
  next hz₁ =>
    apply tsum_congr
    intro i
    simp only [Face.term, plane_lift, cut, rayTerm]
    by_cases hi : |node i ^ 2 * (z.1 - a)| ≤ 2
    · rw [agree _ (hz' _ hi) (le_add_of_nonneg_left (mul_nonneg_of_nonpos_of_nonpos
        ((node_le i).trans (by norm_num)) (sub_nonpos.mpr (le_of_not_ge hz₁))))]
    · rw [χ_zero (lt_trans (by norm_num) (lt_of_not_ge hi)), zero_smul, zero_smul]

lemma smoothAt_above (hf : SmoothOn n f (Ici a ×ˢ univ)) {z : ℝ × Y} (hz : a < z.1) :
    SmoothAt n f z :=
  (hf z ⟨hz.le,trivial⟩).smoothAt (prod_mem_nhds (Ici_mem_nhds hz) univ_mem)

lemma smoothAt_term (hf : SmoothOn n f (Ici a ×ˢ univ)) {z : ℝ × Y} (hz : z.1 < a) (i : Index) :
    SmoothAt n (rayTerm a f i) z := by
  have hpt : ContDiff ℝ n (point a (node i)) :=
    (contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const
  let g (w : ℝ × Y) := (point a (node i) w.1, w.2)
  have hg : SmoothAt n g z := ((SmoothAt.of_contDiff hpt).comp smoothAt_fst).prodMk smoothAt_snd
  have ha : a < (g z).1 := lt_add_of_pos_left _ <|
    mul_pos_of_neg_of_neg (lt_of_le_of_lt (node_le i) (by norm_num)) (sub_neg.mpr hz)
  have hs := (smoothAt_above hf ha).comp hg
  have hc : ContDiff ℝ n (fun w : ℝ × F =>
      weight i • χ (node i ^ 2 * (w.1 - a)) • w.2) :=
    contDiff_const.smul ((χ_cd.comp (contDiff_const.mul
      (contDiff_fst.sub contDiff_const))).smul contDiff_snd)
  have hpair := smoothAt_fst.prodMk hs
  have hout := (Smooth.of_contDiff hc).comp_smoothAt hpair
  exact hout

lemma smoothAt_below (hf : SmoothOn n f (Ici a ×ˢ univ)) {z : ℝ × Y} (hz : z.1 < a) :
    SmoothAt n (ray a f) z := by
  classical
  have hs (I : Finset Index) : SmoothAt n (fun w => ∑ i ∈ I, rayTerm a f i w) z := by
    induction I using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact smoothAt_const
    | @insert i I hi ih =>
      simp only [Finset.sum_insert hi]
      have hadd : ContDiff ℝ n (fun w : F × F => w.1 + w.2) := contDiff_fst.add contDiff_snd
      exact (SmoothAt.of_contDiff hadd).comp ((smoothAt_term hf hz i).prodMk ih)
  obtain ⟨I,hI⟩ := finite_active (sub_neg.mpr hz).ne
  apply (hs I).congr_of_eventuallyEq
  have ht : ContinuousAt (fun w => w.1 - a) z := continuousAt_fst.sub continuousAt_const
  filter_upwards [ht hI, continuousAt_fst (Iio_mem_nhds hz)] with w hw hw'
  rw [ray, ite_eq_right (not_le.mpr hw')]
  exact tsum_eq_sum fun i hi => by rw [rayTerm, χ_zero (hw i hi), zero_smul, smul_zero]

lemma smooth_ray (hf : SmoothOn n f (Ici a ×ˢ univ)) : Smooth n (ray a f) := by
  apply smooth_iff_fits.mpr
  rintro ⟨t,y⟩
  rcases lt_trichotomy t a with h | rfl | h
  · exact (smoothAt_below hf h).fits
  · exact fits_ray_face hf y
  · refine ((smoothAt_above hf (z := (t,y)) h).congr_of_eventuallyEq ?_).fits
    filter_upwards [continuousAt_fst (Ici_mem_nhds h)] with w hw
    exact ite_eq_left hw

end Seeley

public theorem SmoothOn.extend_Ici (hf : SmoothOn n f (Ici a ×ˢ univ)) :
    ∃ g, Smooth n g ∧ EqOn g f (Ici a ×ˢ univ) :=
  ⟨Seeley.ray a f, Seeley.smooth_ray hf, fun _ hz => ite_eq_left hz.1⟩

end Yamabe.Manifolds

end

end OAI

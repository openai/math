module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.PuncturedLines
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.UnramifiedCovers
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCap
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CapBoundary
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Schwarz
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.PlaneMetric
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Area
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Upper bounds at cusps

Area in two situations:

* punctured lines (bound depending only on number of punctures).
  We use annulus estimates, not Gauss–Bonnet;
* finite-type surfaces (also all moments of distance).

Both use radial kernels adapted to ends.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
namespace CompactificationBoundary
open Set Metric Filter Topology MeasureTheory
open scoped UpperHalfPlane ENNReal

section Kernel

def kernel (t r : ℝ) : ℝ :=
  (1 + |Real.log r - t|) ^ (-(3/2 : ℝ)) / r^2

lemma kernel_nonneg (t r) : 0 ≤ kernel t r := by unfold kernel; positivity

lemma kernel_mass : ∃ K : ℝ, 0 < K ∧
    ∀ (a : ℂ) (t : ℝ), (∫ z : ℂ, kernel t ‖z - a‖) = K := by
  let f (x : ℝ) := (1 + ‖x‖) ^ (-(3/2 : ℝ))
  have pos : 0 < ∫ x, f x :=
    integral_pos_of_integrable_nonneg_nonzero
      ((continuous_const.add continuous_norm).rpow_const fun x => Or.inl (show 1 + ‖x‖ ≠ 0 by positivity))
      (integrable_one_add_norm (by norm_num)) (fun x => by dsimp [f]; positivity)
      (show f 0 ≠ 0 by simp [f])
  refine ⟨(2:ℕ) • volume.real (ball (0:ℂ) 1) • ∫ x, f x, ?_, fun a t => ?_⟩
  · have : 0 < volume.real (ball (0:ℂ) 1) :=
      ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
    rw [nsmul_eq_mul, smul_eq_mul]
    positivity
  rw [integral_sub_right_eq_self (fun z : ℂ => kernel t ‖z‖), integral_fun_norm_addHaar,
    Complex.finrank_real_complex, ← Real.range_exp, ← image_univ,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn,
    setIntegral_univ, ← integral_sub_right_eq_self f t]
  congr 2
  apply integral_congr_ae
  filter_upwards with x
  simp only [abs_of_pos (Real.exp_pos _), smul_eq_mul, kernel, Real.log_exp,
    show (2:ℕ)-1 = 1 from rfl, pow_one, f, Real.norm_eq_abs]
  field_simp

lemma kernel_int (a : ℂ) (t : ℝ) : Integrable (fun z : ℂ => kernel t ‖z - a‖) := by
  obtain ⟨_,pos,h⟩ := kernel_mass
  by_contra hh
  exact pos.ne ((integral_undef hh).symm.trans (h a t))

lemma kernel_bound {r t s C : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (h : s * r * (1 + |Real.log r - t|) ≤ C) :
    s^2 * (1 + |Real.log r - t|) ^ (1/2:ℝ) ≤ C^2 * kernel t r := by
  have p : 0 < 1 + |Real.log r - t| := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2)
    (kernel_nonneg _ _))
  rw [kernel, show (1/2:ℝ) = 2 + -(3/2) by norm_num, Real.rpow_add p, Real.rpow_two]
  exact le_of_eq (by field_simp)

end Kernel

variable [Hull] [Keel]
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    {p : ℍ → S} {g : ConformalMetric S}

/-- Test by exponentiating into an annulus (possibly punctured disk).
Cf. SchwarzBounds broadness estimates. -/
lemma annulus (hp : Model .hyp p) (hg : Fits .hyp p g)
    (c : Tile S) (a z : ℂ) (hne : z ≠ a) {b : ℝ}
    (hb : ∀ w : ℂ, w ≠ a → w ∉ c.source → b ≤ |Real.log ‖z-a‖ - Real.log ‖w-a‖|)
    (hz : z ∈ c.source) :
    g.stretch c z * ‖z-a‖ * b ≤ 2 := by
  have spos := g.pos _ hz
  rcases le_or_gt b 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans (by norm_num)
  let f (v : ℂ) := a + (z-a) * Complex.exp v
  have m : MapsTo f (ball 0 b) c.source := by
    intro v hv
    have ne := sub_ne_zero.mpr hne
    by_contra hv'
    specialize hb (f v) (by simp [f, ne]) hv'
    unfold f at hb
    rw [add_sub_cancel_left, norm_mul, Complex.norm_exp, Real.log_mul (by positivity)
      (Real.exp_pos _).ne', Real.log_exp, sub_add_cancel_left, abs_neg] at hb
    exact not_lt_of_ge hb ((Complex.abs_re_le_norm _).trans_lt (mem_ball_zero_iff.mp hv))
  simpa [f] using (le_div_iff₀ h).mp
    (tile_test hp hg c f h (fun _ _ => by unfold f; fun_prop) m)

section Line
open TopologicalSpace
variable {U : Opens ℂ} {p : ℍ → U} {g : ConformalMetric U}

lemma nearest [Nonempty U] (hU : ((U : Set ℂ)ᶜ).Finite)
    (hp : Model .hyp p) (hg : Fits .hyp p g)
    {z} (hz : z ∈ (openTile U).source) :
    ∃ a ∈ (U : Set ℂ)ᶜ, ∃ b ∈ (U : Set ℂ)ᶜ,
      g.stretch (openTile U) z ^ 2 ≤ 4^2 * kernel (Real.log ‖b - a‖) ‖z - a‖ := by
  have zu := openTile_source U ▸ hz
  have nt := two_missing U hp
  obtain ⟨a,ha,min⟩ := Set.exists_min_image _ (fun a => dist a z) hU nt.nonempty
  obtain ⟨b,hb,gap⟩ := Set.exists_min_image _
    (fun b => |Real.log ‖z-a‖ - Real.log ‖b-a‖|) (hU.sdiff (t := {a})) (nt.exists_ne a)
  have ne : z ≠ a := fun h => ha (h ▸ zu)
  have pos : 0 < ‖z-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  refine ⟨a,ha,b,hb.1,le_trans ?_ (kernel_bound pos (g.pos _ hz).le ?_)⟩
  · exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow (by simp) (by norm_num))
  rw [mul_add, mul_one, show (4 : ℝ) = 2 + 2 by norm_num]
  apply add_le_add
  · apply (le_div_iff₀ pos).mp
    apply schwarz hp hg _ pos
    rw [openTile_source, ← dist_eq_norm, dist_comm]
    exact fun w hw => Classical.byContradiction fun h => (min w h).not_gt hw
  · exact annulus hp hg _ a _ ne (by rw [openTile_source]; exact fun w h h' => gap w ⟨h',h⟩) hz

theorem area (N : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {U : Opens ℂ}, ((U : Set ℂ)ᶜ).Finite → ((U : Set ℂ)ᶜ).ncard ≤ N →
      ∀ {p : ℍ → U} {g}, Model .hyp p → Fits .hyp p g → g.area.real univ ≤ C := by
  obtain ⟨K,pos,mass⟩ := kernel_mass
  refine ⟨(N+1:ℝ)^2 * (4^2 * K), by positivity, ?_⟩
  intro U hU hN p g hp hg
  have : Nonempty U := ⟨p UpperHalfPlane.I⟩
  let c := openTile U
  let A := hU.toFinset
  let f (w : ℂ × ℂ) (z : ℂ) := 4^2 * kernel (Real.log ‖w.2 - w.1‖) ‖z - w.1‖
  have int w : Integrable (f w) := (kernel_int _ _).const_mul _
  have nn w z : 0 ≤ f w z := mul_nonneg (by norm_num) (kernel_nonneg ..)
  let F z := ∑ w ∈ A ×ˢ A, f w z
  have hb : g.area univ ≤ ENNReal.ofReal (∫ z, F z) := by
    rw [← openTile_target U, ← c.image_source_eq_target,
      g.isArea c c.open_source.measurableSet Subset.rfl,
      ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun _ _ => int _)
        (Eventually.of_forall fun z => Finset.sum_nonneg fun w _ => nn w z)]
    apply le_trans _ (setLIntegral_le_lintegral c.source _)
    refine setLIntegral_mono' c.open_source.measurableSet fun z hz => ENNReal.ofReal_le_ofReal ?_
    obtain ⟨a,ha,b,hb,h⟩ := nearest hU hp hg hz
    refine h.trans (show f (a,b) z ≤ F z from
      Finset.single_le_sum (f := fun w => f w z) (fun w _ => nn w z) ?_)
    exact Finset.mem_product.mpr ⟨hU.mem_toFinset.mpr ha, hU.mem_toFinset.mpr hb⟩
  have eq : (∫ z, F z) = (A.card:ℝ)^2 * (4^2 * K) := by
    unfold F
    rw [integral_finsetSum _ fun _ _ => int _]
    simp only [f, integral_const_mul, mass, Finset.sum_const, Finset.card_product,
      nsmul_eq_mul, Nat.cast_pow, ← sq]
  rw [eq] at hb
  apply le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb)
  rw [ENNReal.toReal_ofReal (by positivity)]
  have : (A.card:ℝ) ≤ N := by exact_mod_cast ((ncard_eq_toFinset_card _ hU) ▸ hN)
  gcongr
  linarith

end Line

open Function.Periodic

attribute [local instance] QuotientMetricDescent.connected

lemma disk_depth (hp : Model .hyp p) (hg : Fits .hyp p g)
    (c : Tile S) (cs : c.source = ball 0 1 \ {0}) (x : S) :
    ∃ C : ℝ, ∀ᶠ z : ℂ in 𝓝[≠] 0,
      g.d x (c z) ≤ C + Real.log (-Real.log ‖z‖) := by
  have : ConnectedSpace S := hp.surj.connectedSpace hp.cover.continuous
  have sub : sphere (0 : ℂ) (Real.exp (-1)) ⊆ c.source := by
    rw [cs]
    intro z hz
    rw [mem_sphere, dist_zero_right] at hz
    simp [mem_ball, hz, (norm_pos_iff.mp (hz.symm ▸ Real.exp_pos _))]
  obtain ⟨C,hC⟩ := ((isCompact_sphere (0 : ℂ) _).image_of_continuousOn
    (g.continuous_d.comp_continuousOn
      (continuousOn_const (c := x) |>.prodMk (c.continuousOn.mono sub)))).bddAbove
  let q (y : ℍ) := qParam (2 * Real.pi) y
  have norm y : ‖q y‖ = Real.exp (-y.im) := by
    unfold q
    rw [norm_qParam, UpperHalfPlane.coe_im]
    congr 1
    have := Real.pi_pos
    field_simp
  have h : Hol (c ∘ q) := by
    intro y
    have m : q y ∈ c.source := by
      rw [cs]
      refine ⟨?_, norm_pos_iff.mp ((norm y).symm ▸ Real.exp_pos _)⟩
      simpa [mem_ball, norm] using y.im_pos
    exact (c.hol m).comp y ((holAt_iff_analyticAt.mpr
      (show AnalyticAt ℂ (qParam _) _ by unfold qParam; fun_prop)).comp y
      (QuotientMetricDescent.coord_hol .hyp y))
  refine ⟨C, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) (Real.exp_pos (-1))),
    self_mem_nhdsWithin] with z hz hz0
  have zn : ‖z‖ < 1 := (mem_ball_zero_iff.mp hz).trans (by simp)
  let y : ℍ := ⟨invQParam (2 * Real.pi) z,
    im_invQParam_pos_of_norm_lt_one Real.two_pi_pos zn hz0⟩
  let w : ℍ := ⟨⟨y.re, 1⟩, zero_lt_one⟩
  have s : q w ∈ sphere (0 : ℂ) (Real.exp (-1)) := by rw [mem_sphere, dist_zero_right, norm]; rfl
  have e : q y = z := qParam_right_inv Real.two_pi_pos.ne' hz0
  rw [← e, norm, Real.log_exp, neg_neg]
  apply (g.d_triangle _ (c (q w)) _).trans
  refine add_le_add (hC ⟨_,s,rfl⟩) ((plane_contract hp hg h w y).trans ?_)
  have ge : 1 ≤ y.im := by
    simpa [← e, norm] using (mem_ball_zero_iff.mp hz).le
  rw [UpperHalfPlane.dist_of_re_eq (show w.re = y.re from rfl),
    show w.im = 1 from rfl, Real.log_one, dist_zero_left, Real.norm_of_nonneg (Real.log_nonneg ge)]

omit [Hull] [Keel] in
open Real in
lemma log_bound_moment (C m : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ d, 0 ≤ d → d ≤ C + log t →
      (1+d)^m ≤ t ^ (1/2:ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (2 * max m 0) (show (0:ℝ) < 1/2 by norm_num)).bound
    zero_lt_one
  filter_upwards [h, eventually_ge_atTop 1, tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    tendsto_log_atTop.eventually (eventually_ge_atTop (1+C))]
    with t ht t1 t2 tC d hd hle
  rw [one_mul, rpow_mul (log_nonneg t1), rpow_two,
    norm_of_nonneg (by positivity), norm_of_nonneg (by positivity)] at ht
  exact (rpow_le_rpow_of_exponent_le (by simpa) (le_max_left m 0)).trans
    ((rpow_le_rpow (by positivity) (by nlinarith only [hle,tC,t2]) (le_max_right ..)).trans ht)

lemma disk_bound (hp : Model .hyp p) (hg : Fits .hyp p g)
    (c : Tile S) (cs : c.source = ball 0 1 \ {0}) (x : S) (m : ℝ) :
    ∀ᶠ z : ℂ in 𝓝[≠] 0, z ∈ c.source ∧
      g.stretch c z ^ 2 * (1 + g.d x (c z)) ^ m ≤ 4^2 * kernel 0 ‖z‖ := by
  obtain ⟨C,hC⟩ := disk_depth hp hg c cs x
  have ty : Tendsto (fun z : ℂ => -Real.log ‖z‖) (𝓝[≠] 0) atTop :=
    tendsto_neg_atTop_iff.mpr (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero)
  filter_upwards [hC, ty.eventually (log_bound_moment C m), ty.eventually (eventually_ge_atTop 1),
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ zero_lt_one), self_mem_nhdsWithin]
    with z h1 h2 h3 hz hz0
  have zs : z ∈ c.source := cs.symm ▸ ⟨hz,hz0⟩
  refine ⟨zs, le_trans ?_ (kernel_bound (norm_pos_iff.mpr hz0) (g.pos _ zs).le ?_)⟩
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine (h2 _ (g.d_nonneg ..) h1).trans (Real.rpow_le_rpow (by linarith) ?_ (by norm_num))
    rw [sub_zero]
    linarith only [neg_le_abs (Real.log ‖z‖)]
  · have b : g.stretch c z * ‖z-0‖ * (-Real.log ‖z‖) ≤ 2 :=
      annulus hp hg c _ _ hz0 (by
        intro w wn hw
        have ge : 1 ≤ ‖w‖ := le_of_not_gt fun h =>
          hw (cs.symm ▸ ⟨mem_ball_zero_iff.mpr h, wn⟩)
        rw [sub_zero, sub_zero]
        exact le_trans (by linarith only [Real.log_nonneg ge]) (neg_le_abs _)) zs
    rw [sub_zero] at b
    rw [sub_zero, abs_of_nonpos (by linarith)]
    linarith only [b, mul_le_mul_of_nonneg_left h3
      (mul_nonneg (g.pos _ zs).le (norm_nonneg z))]

variable [MeasurableSpace S] [BorelSpace S]

omit [MeasurableSpace S] [BorelSpace S] [Hull] [Keel] in
lemma continuous_moment [PreconnectedSpace S] (g : ConformalMetric S) (x : S) (m : ℝ) :
    Continuous (fun y => (1 + g.d x y) ^ m) :=
  (continuous_const.add (g.continuous_d.comp (continuous_const.prodMk continuous_id))).rpow_const
    fun y => Or.inl (show 1 + g.d x y ≠ 0 by linarith [g.d_nonneg x y])

lemma disk_int (hp : Model .hyp p) (hg : Fits .hyp p g)
    (c : Tile S) (cs : c.source = ball 0 1 \ {0}) (x : S) (m : ℝ) :
    IntegrableAtFilter (fun y => (1 + g.d x y) ^ m) (map c (𝓝[≠] 0)) g.area := by
  have : ConnectedSpace S := hp.surj.connectedSpace hp.cover.continuous
  obtain ⟨t,ht,tz,b⟩ := mem_nhdsWithin.mp (disk_bound hp hg c cs x m)
  let s := t ∩ {0}ᶜ
  have ms : MeasurableSet s := ht.measurableSet.inter (measurableSet_singleton _).compl
  have cont := continuous_moment g x m
  refine ⟨c '' s, image_mem_map (inter_mem (mem_nhdsWithin_of_mem_nhds (ht.mem_nhds tz)) self_mem_nhdsWithin),
    cont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, g.area_lintegral c ms (fun _ hz => (b hz).1)
    cont.enorm.aemeasurable]
  have ki : Integrable (fun z : ℂ => 4^2 * kernel 0 ‖z‖) := by
    simpa using (kernel_int 0 0).const_mul (4^2)
  apply lt_of_le_of_lt _ ki.hasFiniteIntegral
  apply le_trans _ (setLIntegral_le_lintegral s _)
  refine setLIntegral_mono' ms fun z hz => ?_
  have := g.d_nonneg x (c z)
  rw [Real.enorm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    ← ENNReal.ofReal_mul (by positivity)]
  exact (ENNReal.ofReal_le_ofReal (b hz).2).trans (Real.ofReal_le_enorm _)

lemma moment {k : Kind} {p : k.Plane → S} (hp : Fleet k p) (hg : Fits k p g)
    (x : S) (m : ℝ) :
    Integrable (fun y => (1 + g.d x y)^m) g.area := by
  have : ConnectedSpace S := hp.surj.connectedSpace hp.cover.continuous
  cases k with
  | flat =>
    rw [← integrableOn_univ]
    have := hp.flat rfl
    exact (continuous_moment g x m).continuousOn.integrableOn_compact isCompact_univ
  | hyp =>
    obtain ⟨A⟩ := hp.cap
    refine integrable_iff_integrableAtFilter_cocompact.mpr
      ⟨?_, (continuous_moment g x m).locallyIntegrable⟩
    obtain ⟨J,_,c,he,cs⟩ := CoverCompactification.ends A
    let := Fintype.ofFinite J
    rw [← he.total, ← Finset.sup_univ_eq_iSup]
    exact Finset.sup_induction
      (p := fun l => IntegrableAtFilter (fun y => (1 + g.d x y)^m) l g.area)
      ⟨∅, by simp, by simp⟩
      (fun _ a _ b => IntegrableAtFilter.sup_iff.mpr ⟨a,b⟩)
      (fun i _ => disk_int hp.toModel hg (c i) (cs i) x m)

end CompactificationBoundary

public theorem Plank.of_prerequisites [Hull] [Keel] : Plank where
  uniform := CompactificationBoundary.uniform
  line := CompactificationBoundary.line
  schwarz := CompactificationBoundary.schwarz
  disk := CompactificationBoundary.disk
  area := CompactificationBoundary.area
  near := CompactificationBoundary.near
  far := CompactificationBoundary.far

open MeasureTheory in
public theorem CompatibleLocalPrices.of_prerequisites [Hull] [Keel] : CompatibleLocalPrices where
  moment := CompactificationBoundary.moment
  finite {S _ _ _ _ _ k p g} hp hg := by
    apply (integrable_const_iff_isFiniteMeasure (one_ne_zero (α := ℝ))).mp
    simpa using CompactificationBoundary.moment hp hg (p (Classical.arbitrary _)) 0
  dominates := CompactificationBoundary.dominates

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

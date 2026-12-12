module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetric
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SphereDegree
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Schwarz
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.PlaneMetric
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Axes
import OAI.NumberTheory.Transcendence.Curves.Localization.Schottky
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.Complex.BorelCaratheodory

/-!
# Near the edge of a Cap

An extremal disk near an end has its half-disk trapped there by
properness. This yields cusp lower bounds by Borel–Carathéodory applied
to log transverse coordinate. We also deduce that the inclusion of a
finite-type surface into its compactification is Lipschitz.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CompactificationBoundary

open Set Metric Topology Filter
open scoped UpperHalfPlane

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    {p : ℍ → S} {g : ConformalMetric S}

attribute [local instance] QuotientMetricDescent.connected

lemma shelter [Keel] (hp : Model .hyp p) (hg : Fits .hyp p g)
    (A : Cap S) {t : A.X} (ht : t ∉ range A.ι) {U : Set S}
    (hU : U ∈ comap A.ι (𝓝 t)) :
    ∀ᶠ x in comap A.ι (𝓝 t),
      ∃ f : ℂ → S, (∀ z ∈ ball 0 (1/2), HolAt f z ∧ f z ∈ U) ∧
        f 0 = x ∧ g.speed f 0 = 2 := by
  have : ConnectedSpace S := hp.surj.connectedSpace hp.cover.continuous
  let := g.metricSpace
  have : ProperSpace S := ⟨(Keel.mile hp hg).compact⟩
  obtain ⟨V, hV, sub⟩ := mem_comap.mp hU
  obtain ⟨K, hK, cl, kv⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem hV ((A.finite.sdiff (t := {t})).isClosed.isOpen_compl.mem_nhds
      (by simp)))
  have hx : t ∈ interior K := mem_interior_iff_mem_nhds.mpr hK
  let B := A.ι ⁻¹' frontier K
  have fin : IsCompact B := by
    rw [A.embed.isEmbedding.isCompact_iff]
    unfold B
    rw [image_preimage_eq_of_subset ?_]
    · exact isClosed_frontier.isCompact
    · intro z hz
      by_contra h
      exact (kv (cl.frontier_subset hz)).2 ⟨h, fun he => hz.2 (he.symm ▸ hx)⟩
  let R := 2 * Real.artanh (1/2)
  have miss : t ∉ A.ι '' cthickening R B := fun h => ht (image_subset_range _ _ h)
  rw [eventually_comap]
  filter_upwards [isOpen_interior.mem_nhds hx,
    ((fin.cthickening.image A.embed.continuous).isClosed.isOpen_compl.mem_nhds miss)]
    with _ ib mb x rfl
  obtain ⟨f,hf,rfl,hs,hd⟩ := extremal hp hg x
  have subD : ball (0 : ℂ) (1/2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have small : (A.ι ∘ f) '' ball 0 (1/2) ⊆ interior K := by
    refine IsPreconnected.subset_left_of_subset_union isOpen_interior cl.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) ?_
      ⟨_, ⟨0, mem_ball_self (by norm_num), rfl⟩, ib⟩ ?_
    swap
    · exact (convex_ball (0 : ℂ) _).isPreconnected.image _ fun z hz =>
        (A.embed.continuous.continuousAt.comp (hf z (subD hz)).continuousAt).continuousWithinAt
    · rintro _ ⟨z,hz,rfl⟩
      by_contra he
      have fk : f z ∈ B := by
        simpa [B, frontier, cl.closure_eq, and_comm] using he
      refine mb ⟨_, mem_cthickening_of_dist_le _ _ _ _ fk ?_, rfl⟩
      rw [dist_comm]
      apply Axis.radius_strict.le_iff_le.mp
      apply ((hd z (subD hz)).trans (mem_ball_zero_iff.mp hz).le).trans
      dsimp only [R]
      rw [mul_div_cancel_left₀ _ (by norm_num), Real.tanh_artanh (by constructor <;> norm_num)]
  exact ⟨f, fun z hz => ⟨hf z (subD hz),
    sub (kv (interior_subset (small ⟨z,hz,rfl⟩))).1⟩, rfl, hs⟩

lemma log_bound {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 (1/2)))
    (hn : ∀ z ∈ ball 0 (1/2), f z ≠ 0 ∧ ‖f z‖ < 1) :
    ‖deriv f 0‖ ≤ 4 * ‖f 0‖ * |Real.log ‖f 0‖| := by
  have hr : (0 : ℝ) < 1/2 := by norm_num
  obtain ⟨l, dl, e, base⟩ := Curves.Kernel.Disc.exists_log hr hf (fun z hz => (hn z hz).1)
  have h0 := mem_ball_self (x := (0 : ℂ)) hr
  have d := (dl.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have de : HasDerivAt f (Complex.exp (l 0) * deriv l 0) 0 :=
    d.cexp.congr_of_eventuallyEq ((isOpen_ball.eventually_mem h0).mono fun z hz => (e z hz).symm)
  rw [de.deriv, e _ h0, norm_mul, ← Complex.log_re, ← base, mul_comm 4, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have neg z (hz : z ∈ ball 0 (1/2)) : (l z).re < 0 := by
    simpa [← e z hz, Complex.norm_exp] using (hn z hz).2
  rw [abs_of_neg (neg 0 h0)]
  have t : Tendsto (fun z : ℂ => 1/2 - ‖z‖) (𝓝[≠] 0) (𝓝 (1/2)) := by
    simpa using tendsto_const_nhds (x := (1/2:ℝ)) |>.sub
      (tendsto_nhdsWithin_of_tendsto_nhds (s := {0}ᶜ) (continuous_norm.tendsto (0:ℂ)))
  suffices ‖deriv l 0‖ * (1/2) ≤ 2 * -(l 0).re by linarith only [this]
  apply le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp d).norm.mul t)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h0), self_mem_nhdsWithin]
    with z hz hz0
  rw [slope_def_field, sub_zero, norm_div, div_mul_eq_mul_div, div_le_iff₀ (norm_pos_iff.mpr hz0),
    ← le_div_iff₀ (sub_pos.mpr (mem_ball_zero_iff.mp hz))]
  exact Complex.borelCaratheodory_zero (neg_pos.mpr (neg _ h0)) (dl.sub_const (l 0))
    (fun w hw => by simpa using (neg w hw).le) hr hz (by simp)

lemma edge [Keel] (hp : Model .hyp p) (hg : Fits .hyp p g)
    (A : Cap S) {t : A.X} (ht : t ∉ range A.ι)
    (F : S → ℂ) (hF : ∀ᶠ x in comap A.ι (𝓝 t), HolAt F x ∧ F x ≠ 0 ∧ ‖F x‖ < 1) :
    ∀ᶠ x in comap A.ι (𝓝 t), ∀ (c : Tile S), ∀ z ∈ c.source, c z = x →
      ‖deriv (F ∘ c) z‖ ≤ 2 * ‖F x‖ * |Real.log ‖F x‖| * g.stretch c z := by
  filter_upwards [shelter hp hg A ht hF] with _ hf
  obtain ⟨f,hf,rfl,s⟩ := hf
  intro c z hz e
  have b := log_bound (f := F ∘ f)
    (fun w hw => (holAt_iff_analyticAt.mp ((hf w hw).2.1.comp w (hf w hw).1)
      ).differentiableAt.differentiableWithinAt)
    (fun w hw => (hf w hw).2.2)
  obtain ⟨h,h',-⟩ := hf 0 (mem_ball_self (by norm_num))
  have hc := e ▸ c.map_source hz
  have ez : (c.symm ∘ f) 0 = z := by rw [Function.comp_apply, ← e, c.left_inv hz]
  have eg : (F ∘ c) ∘ (c.symm ∘ f) =ᶠ[𝓝 0] F ∘ f :=
    (h.continuousAt.eventually (c.eventually_right_inverse hc)).mono fun _ he => congrArg F he
  have d : DifferentiableAt ℂ (F ∘ c) ((c.symm ∘ f) 0) := by
    rw [ez]
    exact (holAt_iff_analyticAt.mp ((e.symm ▸ h').comp z (c.hol hz))).differentiableAt
  rw [← eg.deriv_eq, deriv_comp 0 d
    (holAt_iff_analyticAt.mp ((c.hol_symm hc).comp 0 h)).differentiableAt, norm_mul, ez] at b
  rw [g.speed_eq h c hc, show c.symm (f 0) = z from ez] at s
  change _ ≤ 4 * ‖F (f 0)‖ * |Real.log ‖F (f 0)‖| at b
  linarith only [mul_le_mul_of_nonneg_right b (g.pos c hz).le,
    congrArg (fun t => t * ‖deriv (F ∘ c) z‖) s]

open TopologicalSpace

section Line

variable [Keel] {U : Opens ℂ} [Nonempty U] {p : ℍ → U} {g : ConformalMetric U}

lemma line_edge (hU : ((U : Set ℂ)ᶜ).Finite)
    (hp : Model .hyp p) (hg : Fits .hyp p g) (t : OnePoint ℂ)
    (ht : ∀ z : ℂ, z ∈ U → ↑z ≠ t)
    (f : ℂ → ℂ) (hf : ∀ᶠ z : ℂ in comap (↑) (𝓝 t),
      z ∈ U → AnalyticAt ℂ f z ∧ f z ≠ 0 ∧ ‖f z‖ < 1) :
    ∀ᶠ z : ℂ in comap (↑) (𝓝 t), z ∈ U →
      ‖deriv f z‖ ≤ 2 * ‖f z‖ * |Real.log ‖f z‖| * g.stretch (openTile U) z := by
  have out : t ∉ range (Sail.cap U hU).ι := by
    rintro ⟨x,h⟩
    exact ht x x.property h
  let F : U → ℂ := f ∘ Subtype.val
  have good : ∀ᶠ x in comap (Sail.cap U hU).ι (𝓝 t),
      HolAt F x ∧ F x ≠ 0 ∧ ‖F x‖ < 1 :=
    eventually_comap.mpr ((eventually_comap.mp hf).mono fun _ ha x hx =>
      let h := ha x hx x.property
      ⟨(holAt_iff_analyticAt.mpr h.1).comp x (contMDiff_subtype_val x), h.2⟩)
  refine eventually_comap.mpr ((eventually_comap.mp (edge hp hg (Sail.cap U hU) out F good)).mono
    fun _ ha z hz zu => ?_)
  have zs : z ∈ (openTile U).source := (openTile_source U).symm ▸ zu
  have e : F ∘ openTile U =ᶠ[𝓝 z] f :=
    ((openTile U).eventually_left_inverse zs).mono fun _ h => congrArg f h
  rw [← e.deriv_eq]
  exact ha ⟨z,zu⟩ hz (openTile U) z zs (openTile_apply U zu)

public theorem near (hU : ((U : Set ℂ)ᶜ).Finite)
    (hp : Model .hyp p) (hg : Fits .hyp p g) (a : ℂ) (ha : a ∉ U) :
    ∀ᶠ z in 𝓝[≠] a,
      1/2 ≤ ‖z - a‖ * |Real.log ‖z - a‖| * g.stretch (openTile U) z := by
  have h := line_edge hU hp hg ↑a (fun x hx h => ha (OnePoint.coe_injective h ▸ hx)) (· - a)
  rw [OnePoint.comap_coe_nhds] at h
  specialize h ((isOpen_ball.eventually_mem (mem_ball_self (x := a) zero_lt_one)).mono
    fun z hz hzu => ⟨by fun_prop, sub_ne_zero.mpr (fun e => ha (e ▸ hzu)),
      by simpa [mem_ball, dist_eq_norm] using hz⟩)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, nhdsNE_le_cofinite a (mem_cofinite.mpr hU)]
    with z hz hzu
  specialize hz hzu
  simp at hz
  linarith only [hz]

open Bornology

public theorem far (hU : ((U : Set ℂ)ᶜ).Finite)
    (hp : Model .hyp p) (hg : Fits .hyp p g) :
    ∀ᶠ z in cobounded ℂ, 1/2 ≤ ‖z‖ * Real.log ‖z‖ * g.stretch (openTile U) z := by
  have h := line_edge hU hp hg .infty (by simp) (·⁻¹)
  rw [OnePoint.comap_coe_nhds_infty, coclosedCompact_eq_cocompact,
    ← cobounded_eq_cocompact] at h
  have H : ∀ᶠ z in cobounded ℂ, z ≠ 0 ∧ 1 < ‖z‖ := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 1)] with z hz
    exact ⟨norm_pos_iff.mp (zero_lt_one.trans hz), hz⟩
  specialize h (H.mono fun z hz _ =>
    ⟨analyticAt_id.inv hz.1, inv_ne_zero hz.1, by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz.2⟩)
  filter_upwards [h, H, (show (U : Set ℂ) ∈ cobounded ℂ from isBounded_compl_iff.mp hU.isBounded)]
    with z hz h1 zu
  specialize hz zu
  rw [deriv_inv, norm_neg, norm_inv, norm_pow, norm_inv, Real.log_inv, abs_neg,
    abs_of_pos (Real.log_pos h1.2)] at hz
  have := norm_pos_iff.mpr h1.1
  field_simp at hz
  linarith only [hz]

end Line

section Domination

def ratioOK (g : ConformalMetric S) (A : Cap S) (h : ConformalMetric A.X) (x : S) (C : ℝ) : Prop :=
  ∃ (c : Tile S), ∃ z ∈ c.source, c z = x ∧ h.speed (A.ι ∘ c) z ≤ C * g.stretch c z

lemma ratioLoc [Keel] {k : Kind} {p : k.Plane → S}
    (hp : Fleet k p) (hg : Fits k p g) (A : Cap S) (h : ConformalMetric A.X) (t : A.X) :
    ∃ C, ∀ᶠ x in comap A.ι (𝓝 t), ratioOK g A h x C := by
  by_cases m : t ∈ range A.ι
  · obtain ⟨x,rfl⟩ := m
    rw [← A.embed.isInducing.nhds_eq_comap]
    obtain ⟨c,z,rfl⟩ := Tile.exists_center x
    rw [← c.map_nhds_eq z]
    let f := h.pullback A.ι A.hol A.embed.isLocalHomeomorph
    obtain ⟨C,b⟩ := exists_gt (f.stretch c 0 / g.stretch c 0)
    have u := c.open_source.mem_nhds z
    refine ⟨C,eventually_map.mpr ?_⟩
    filter_upwards [u, ((f.smooth c).continuousOn.continuousAt u).div
      ((g.smooth c).continuousOn.continuousAt u) (g.pos _ z).ne' (gt_mem_nhds b)]
      with z hz hb
    exact ⟨c, z, hz, rfl, ((div_lt_iff₀ (g.pos _ hz)).mp hb).le⟩
  cases k with
  | flat =>
    have := hp.flat rfl
    refine ⟨0, eventually_comap.mpr ?_⟩
    filter_upwards [(isCompact_range A.embed.continuous).isClosed.isOpen_compl.mem_nhds m]
      with _ hu x hx
    exact (hu ⟨x,hx⟩).elim
  | hyp =>
    obtain ⟨d,z,rfl⟩ := Tile.exists_center t
    let F := d.symm ∘ A.ι
    have nh : Tendsto A.ι (comap A.ι (𝓝 (d 0))) (𝓝 (d 0)) := tendsto_comap
    have ev := nh.eventually (d.open_target.eventually_mem (d.map_source z))
    have tz : Tendsto F (comap A.ι (𝓝 (d 0))) (𝓝 0) := by
      simpa only [d.left_inv z] using (d.continuousAt_symm (d.map_source z)).tendsto.comp nh
    have good : ∀ᶠ x in comap A.ι (𝓝 (d 0)), HolAt F x ∧ F x ≠ 0 ∧ ‖F x‖ < 1 := by
      filter_upwards [ev, tz (ball_mem_nhds _ zero_lt_one)] with x hx hb
      refine ⟨(d.hol_symm hx).comp x (A.hol x), fun e => m ⟨x,?_⟩, mem_ball_zero_iff.mp hb⟩
      rw [← e]
      exact (d.right_inv hx).symm
    obtain ⟨C,b⟩ := exists_gt (h.stretch d 0)
    refine ⟨C * 2, ?_⟩
    filter_upwards [ev, good, edge hp.toModel hg A m F good,
      tz ((h.smooth d).continuousOn.continuousAt (d.open_source.mem_nhds z) (gt_mem_nhds b))]
      with x hx hx' he hb
    obtain ⟨c,w,rfl⟩ := Tile.exists_center x
    refine ⟨c,0,w,rfl,?_⟩
    rw [h.speed_eq ((A.hol _).comp _ (c.hol w)) d hx, mul_assoc]
    refine mul_le_mul (le_of_lt hb) ?_ (norm_nonneg _) ((h.pos _ z).trans b).le
    refine (he c 0 w rfl).trans (mul_le_mul_of_nonneg_right ?_ (g.pos _ w).le)
    have pos := norm_pos_iff.mpr hx'.2.1
    rw [abs_of_neg (Real.log_neg pos hx'.2.2)]
    linarith only [mul_le_mul_of_nonneg_left (Real.neg_inv_le_log pos.le) pos.le,
      mul_inv_cancel₀ pos.ne']

public theorem dominates [Keel] {k : Kind} {p : k.Plane → S}
    (hp : Fleet k p) (hg : Fits k p g) (A : Cap S) (h : ConformalMetric A.X) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, h.d (A.ι x) (A.ι y) ≤ C * g.d x y := by
  have : ConnectedSpace S := hp.surj.connectedSpace hp.cover.continuous
  obtain ⟨C,pos,b⟩ : ∃ C : ℝ, 0 < C ∧ ∀ x, ratioOK g A h x C := by
    by_contra! bad
    choose x hx using fun n : ℕ => bad (n + 1) (by positivity)
    obtain ⟨t,s,hs,ht⟩ := CompactSpace.tendsto_subseq (A.ι ∘ x)
    obtain ⟨B,hB⟩ := ratioLoc hp hg A h t
    have ht' : Tendsto (x ∘ s) atTop (comap A.ι (𝓝 t)) := tendsto_comap_iff.mpr ht
    obtain ⟨n,⟨c,z,hz,e,hb⟩,hn⟩ := ((ht'.eventually hB).and
      ((tendsto_natCast_atTop_atTop.comp hs.tendsto_atTop).eventually (eventually_ge_atTop B))).exists
    change B ≤ (s n : ℝ) at hn
    exact hx (s n) ⟨c,z,hz,e,hb.trans
      (mul_le_mul_of_nonneg_right (by linarith) (g.pos c hz).le)⟩
  refine ⟨C,pos,fun x y => ?_⟩
  suffices h.ed (A.ι x) (A.ι y) ≤ ENNReal.ofReal (C * g.d x y) from
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top this).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg pos.le (g.d_nonneg x y)))
  refine iSup₂_le fun f hf => ?_
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal (g.dist_le (f := f ∘ A.ι) ?_ x y)
  intro t
  obtain ⟨c,z,hz,rfl,bz⟩ := b t
  rw [g.lipAt_iff c hz]
  have u := (hf _).pitch ((A.hol _).comp _ (c.hol hz))
  rw [one_mul] at u
  exact u.mono bz

end Domination

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CompactificationBoundary

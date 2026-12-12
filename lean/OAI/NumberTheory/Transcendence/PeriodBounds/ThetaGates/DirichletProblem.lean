module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.DiskExcursions
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PoissonExtension
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.AnnulusEstimates
import OAI.Analysis.Harmonic.Composition
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Solving Dirichlet; disk realization

For bounded open sets in the plane with exterior tangent balls.
Continuous data on the frontier. Use a Perron envelope.
Also realize harmonic measure by a universal cover disk; see the
last section (and `Sail` for obtaining such disks).

The proof follows earlier work (including OAI.NumberTheory.Transcendence HodgeBounds.AnnularComparison
for Harnack which we apply directly, OAI.Analysis.Harmonic.Subharmonic for potential
theory, mathlib). Cf. especially the Dirichlet problem on a disk
(`OAI.Analysis.Harmonic.Subharmonic.Poisson`, e.g. barriers). Classical mathematics.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open Set Metric Filter MeasureTheory OAI.Analysis.Harmonic
open scoped Topology
variable {s : Set ℂ} {z : ℂ}

namespace ExteriorBallDomain

public lemma compact (h : ExteriorBallDomain s) : IsCompact (closure s) :=
  h.bounded.isCompact_closure

public lemma shore (h : ExteriorBallDomain s) : IsCompact (frontier s) :=
  h.compact.of_isClosed_subset isClosed_frontier frontier_subset_closure

public lemma int_cl (h : ExteriorBallDomain s) : interior (closure s) = s := by
  refine Subset.antisymm ?_ (interior_maximal subset_closure h.isOpen)
  intro z hz
  by_contra zn
  have hf : z ∈ frontier s := ⟨interior_subset hz, fun w => zn (interior_subset w)⟩
  obtain ⟨a, ne, dis⟩ := h.tangent z hf
  have hc : z ∈ closure (ball a (dist z a)) := by
    rw [closure_ball _ (dist_ne_zero.mpr ne), mem_closedBall]
  have ds := ((dis.closure_right isOpen_ball).mono_right interior_subset).closure_left
    isOpen_interior
  exact disjoint_left.mp ds hc hz

variable {f g : ℂ → ℝ}

/-- Rational barrier. -/
lemma barrier (h : ExteriorBallDomain s) (hz : z ∈ frontier s) :
    ∃ g : ℂ → ℝ, OAI.Analysis.Harmonic.Subharmonic g (closure s) ∧ g z = 0 ∧
      ∀ w ∈ closure s, w ≠ z → g w < 0 := by
  obtain ⟨a, ne, dis⟩ := h.tangent z hz
  let b (w : ℂ) := (z-a) / (w-a)
  have p := dist_pos.mpr ne
  have gap (w) (hw : w ∈ closure s) : dist z a ≤ dist w a :=
    le_of_not_gt (fun hh => disjoint_left.mp (dis.closure_right isOpen_ball) hh hw)
  have nne (w) (hw : w ∈ closure s) := sub_ne_zero.mpr
    (dist_pos.mp (p.trans_le (gap w hw)))
  refine ⟨fun w => (b w).re + -1, OAI.Analysis.Harmonic.Subharmonic.add_const
    (OAI.Analysis.Harmonic.Subharmonic.harmonicOnNhd fun w hw => AnalyticAt.harmonicAt_re ?_) _, ?_, ?_⟩
  · unfold b
    fun_prop (disch := exact nne _ hw)
  · simp [b, sub_ne_zero.mpr ne]
  intro w hw wn
  have bd : ‖b w‖ ≤ 1 := by
    unfold b
    rw [norm_div, ← dist_eq_norm, ← dist_eq_norm]
    exact div_le_one_of_le₀ (gap w hw) dist_nonneg
  have ne1 : b w ≠ 1 := by
    unfold b
    rwa [Ne, div_eq_one_iff_eq (nne w hw), sub_left_inj, eq_comm]
  have pos := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne1))
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub] at pos
  simp [Complex.normSq_eq_norm_sq] at pos
  dsimp
  linarith only [pos, pow_le_pow_left₀ (norm_nonneg _) bd 2]

def subsolutions (s : Set ℂ) (f : ℂ → ℝ) : Set (ℂ → ℝ) :=
  {g | OAI.Analysis.Harmonic.Subharmonic g (closure s) ∧ ∀ z ∈ frontier s, g z ≤ f z}

lemma touch (h : ExteriorBallDomain s) (hf : ContinuousOn f (frontier s)) (hz : z ∈ frontier s)
    {a : ℝ} (ha : a < f z) :
    ∃ g ∈ subsolutions s f, a < g z := by
  obtain ⟨b, ab, bz⟩ := exists_between ha
  obtain ⟨g, gp, gz, neg⟩ := h.barrier hz
  let t := frontier s ∩ f ⁻¹' Iic b
  have ct : IsCompact t := h.shore.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_frontier isClosed_Iic) inter_subset_left
  have gn (w) (hw : w ∈ t) := neg w (frontier_subset_closure hw.1) (fun e => by
    subst w; exact bz.not_ge hw.2)
  obtain ⟨C, c⟩ := (ct.image_of_continuousOn
    (((hf.mono inter_subset_left).sub (continuousOn_const (c := b))).div
      (gp.continuousOn.mono (inter_subset_left.trans frontier_subset_closure))
      (fun w hw => (gn w hw).ne))).bddAbove
  refine ⟨_, ⟨(gp.nonneg_mul (abs_nonneg C)).add_const b, ?_⟩, by simpa [gz]⟩
  intro w hw
  rcases le_total (f w) b with low | high
  · have tw : w ∈ t := ⟨hw, low⟩
    exact (le_sub_iff_add_le.mp ((div_le_iff_of_neg (gn w tw)).mp
      ((c (mem_image_of_mem _ tw)).trans (le_abs_self _))))
  · have : g w ≤ 0 := by
      by_cases e : w = z
      · simp [e, gz]
      · exact (neg w (frontier_subset_closure hw) e).le
    exact add_le_of_nonpos_of_le (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) this) high

def envelope (s : Set ℂ) (f : ℂ → ℝ) (z : ℂ) := sSup ((fun g => g z) '' subsolutions s f)

lemma nonempty (h : ExteriorBallDomain s) (hf : ContinuousOn f (frontier s)) : (subsolutions s f).Nonempty := by
  obtain ⟨c, hc⟩ := (h.shore.image_of_continuousOn hf).bddBelow
  exact ⟨_, OAI.Analysis.Harmonic.Subharmonic.const c, fun _ hz => hc (mem_image_of_mem _ hz)⟩

public lemma max_principle (h : ExteriorBallDomain s) (hf : OAI.Analysis.Harmonic.Subharmonic f (closure s)) (a : ℝ)
    (ha : ∀ z ∈ frontier s, f z ≤ a) : ∀ z ∈ closure s, f z ≤ a :=
  hf.le_const h.compact fun z hz => ha z (frontier_closure_subset hz)

lemma envelope_le (h : ExteriorBallDomain s) (hf : ContinuousOn f (frontier s)) {a : ℝ}
    (ha : ∀ g ∈ subsolutions s f, g z ≤ a) : envelope s f z ≤ a :=
  csSup_le ((h.nonempty hf).image _) (by rintro _ ⟨g, hg, rfl⟩; exact ha g hg)

lemma le_envelope (h : ExteriorBallDomain s) (hf : ContinuousOn f (frontier s))
    (hg : g ∈ subsolutions s f) (hz : z ∈ closure s) : g z ≤ envelope s f z := by
  obtain ⟨c, hc⟩ := (h.shore.image_of_continuousOn hf).bddAbove
  refine le_csSup ⟨c, ?_⟩ (mem_image_of_mem _ hg)
  rintro _ ⟨b, hb, rfl⟩
  exact h.max_principle hb.1 c (fun w hw => (hb.2 w hw).trans (hc ⟨_, hw, rfl⟩)) z hz

lemma edge (h : ExteriorBallDomain s) (hf : ContinuousOn f (frontier s)) (hz : z ∈ frontier s) :
    envelope s f z = f z ∧ ContinuousWithinAt (envelope s f) (closure s) z := by
  have zc := frontier_subset_closure hz
  suffices Tendsto (envelope s f) (𝓝[closure s] z) (𝓝 (f z)) by
    have he : envelope s f z = f z :=
      tendsto_nhds_unique (tendsto_pure_nhds _ _) (this.mono_left (pure_le_nhdsWithin zc))
    rwa [and_iff_right he, ContinuousWithinAt, he]
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨g, hg, ag⟩ := h.touch hf hz ha
    filter_upwards [eventually_mem_nhdsWithin, (hg.1.continuousOn z zc).eventually
      (lt_mem_nhds ag)] with w hw gw
    exact lt_of_lt_of_le gw (h.le_envelope hf hg hw)
  · intro a ha
    obtain ⟨b, hb, ab⟩ := h.touch (f := -f) hf.neg hz (neg_lt_neg ha)
    filter_upwards [eventually_mem_nhdsWithin, (hb.1.continuousOn z zc).eventually
      (lt_mem_nhds ab)] with w hw bw
    refine lt_of_le_of_lt (h.envelope_le hf ?_) (show -b w < a by linarith only [show -a < b w from bw])
    intro g hg
    rw [le_neg_iff_add_nonpos_right]
    exact h.max_principle (hg.1.add hb.1) 0 (fun x hx =>
      (add_le_add (hg.2 x hx) (hb.2 x hx)).trans (add_neg_cancel _).le) w hw

lemma lift (h : ExteriorBallDomain s) (hg : g ∈ subsolutions s f)
    {r : ℝ} (hr : 0 < r) (hs : closedBall z r ⊆ s) :
    ∃ u ∈ subsolutions s f, (∀ w, g w ≤ u w) ∧
      OAI.Analysis.Harmonic.Subharmonic u (closedBall z r) ∧ OAI.Analysis.Harmonic.Subharmonic (-u) (closedBall z r) := by
  have gp := hg.1.mono (hs.trans subset_closure)
  have ci := gp.continuousOn.mono sphere_subset_closedBall
  let u := poisson g z r
  have up : OAI.Analysis.Harmonic.Subharmonic u (closedBall z r) :=
    OAI.Analysis.Harmonic.Subharmonic.harmonic (OAI.Analysis.Harmonic.poisson.continuousOn ci) (by
      rw [interior_closedBall _ hr.ne']; exact OAI.Analysis.Harmonic.poisson.harmonic ci)
  have un : OAI.Analysis.Harmonic.Subharmonic (-u) (closedBall z r) :=
    OAI.Analysis.Harmonic.Subharmonic.harmonic up.continuousOn.neg (by
      rw [interior_closedBall _ hr.ne']; exact fun w hw => (OAI.Analysis.Harmonic.poisson.harmonic ci w hw).neg)
  have outside (w) (hw : w ∉ ball z r) : u w = g w := ite_eq_right hw
  have gu (w) : g w ≤ u w := by
    by_cases hw : w ∈ ball z r
    · exact gp.le_poisson hr w (ball_subset_closedBall hw)
    · exact (outside w hw).ge
  have outer : ContinuousOn u (closure s \ ball z r) :=
    (hg.1.continuousOn.mono sdiff_subset).congr (fun _ hw => outside _ hw.2)
  have con : ContinuousOn u (closure s) :=
    (up.continuousOn.union_of_isClosed outer isClosed_closedBall
      (isClosed_closure.sdiff isOpen_ball)).mono (fun w hw => by
        by_cases hd : w ∈ ball z r
        · exact .inl (ball_subset_closedBall hd)
        · exact .inr ⟨hw, hd⟩)
  refine ⟨u, ⟨OAI.Analysis.Harmonic.Subharmonic.of_support con ?_, ?_⟩, gu, up, un⟩
  · intro w hw
    by_cases hd : w ∈ ball z r
    · exact ⟨_, mem_of_superset (isOpen_ball.mem_nhds hd) ball_subset_closedBall,
        u, up, le_rfl, fun _ _ => le_rfl⟩
    · exact ⟨_, mem_interior_iff_mem_nhds.mp hw, g, hg.1, (outside w hd).le, fun _ _ => gu _⟩
  · intro w hw
    rw [outside]
    · exact hg.2 w hw
    · exact fun hd => hw.2 (by rw [h.isOpen.interior_eq]; exact hs (ball_subset_closedBall hd))

lemma approx_disk (h : ExteriorBallDomain s) (hf : ContinuousOn f (frontier s))
    {r : ℝ} (hr : 0 < r) (hs : closedBall z r ⊆ s) (ε : ℝ) (he : 0 < ε) :
    ∃ u : ℂ → ℝ, OAI.Analysis.Harmonic.Subharmonic u (closedBall z r) ∧ OAI.Analysis.Harmonic.Subharmonic (-u) (closedBall z r) ∧
      ∀ w ∈ closedBall z (r/2), dist (envelope s f w) (u w) ≤ ε := by
  obtain ⟨_, ⟨g, hg, rfl⟩, low⟩ := exists_lt_of_lt_csSup
    ((h.nonempty hf).image (fun g => g z))
    (show envelope s f z - ε/4 < envelope s f z by linarith)
  obtain ⟨u, hu, gu, up, un⟩ := h.lift hg hr hs
  refine ⟨u, up, un, fun w hw => ?_⟩
  have uw := h.le_envelope hf hu (subset_closure (hs
    (closedBall_subset_closedBall (half_lt_self hr).le hw)))
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr uw), sub_le_iff_le_add]
  apply h.envelope_le hf
  intro b hb
  obtain ⟨v, hv, vge, vp, vn⟩ := h.lift (f := f) ⟨hu.1.sup hb.1, fun x hx =>
    max_le (hu.2 x hx) (hb.2 x hx)⟩ hr hs
  refine ((le_max_right ..).trans (vge w)).trans ?_
  have har := HodgeBounds.AnnularComparison.local_harnack hr (vp.add un)
    ((vn.add up).congr (fun x _ => by simp only [Pi.neg_apply]; abel)) (fun x _ =>
      sub_nonneg.mpr ((le_max_left ..).trans (vge x))) hw
  have vz := h.le_envelope hf hv (subset_closure (hs (mem_closedBall_self hr.le)))
  simp only [Pi.neg_apply] at har
  linarith only [har, vz, low, gu z]

lemma inland (h : ExteriorBallDomain s) (hf : ContinuousOn f (frontier s)) (hz : z ∈ s) :
    ∃ t ∈ 𝓝 z, OAI.Analysis.Harmonic.Subharmonic (envelope s f) t ∧ OAI.Analysis.Harmonic.Subharmonic (-envelope s f) t := by
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp (h.isOpen.mem_nhds hz)
  obtain ⟨d, -, dp, dt⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose u up un approx using fun i => h.approx_disk hf hr hs _ (dp i)
  have ul : TendstoUniformlyOn u (envelope s f) atTop (closedBall z (r/2)) :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε he =>
      (dt.eventually (gt_mem_nhds he)).mono fun i hi w hw => (approx i w hw).trans_lt hi
  have sm := closedBall_subset_closedBall (x := z) (half_lt_self hr).le
  exact ⟨_, closedBall_mem_nhds z (half_pos hr),
    OAI.Analysis.Harmonic.Subharmonic.uniform_lim ul (.of_forall fun i => (up i).mono sm),
    OAI.Analysis.Harmonic.Subharmonic.uniform_lim ul.neg (.of_forall fun i => (un i).mono sm)⟩

lemma solve (h : ExteriorBallDomain s) (hf : ContinuousOn f (frontier s)) :
    OAI.Analysis.Harmonic.Subharmonic (envelope s f) (closure s) ∧ OAI.Analysis.Harmonic.Subharmonic (-envelope s f) (closure s) ∧
      EqOn (envelope s f) f (frontier s) := by
  have c : ContinuousOn (envelope s f) (closure s) := by
    intro z hz
    by_cases m : z ∈ s
    · obtain ⟨t, ht, p, -⟩ := h.inland hf m
      exact (p.continuousOn.continuousAt ht).continuousWithinAt
    · exact (h.edge hf ⟨hz, fun w => m (interior_subset w)⟩).2
  refine ⟨OAI.Analysis.Harmonic.Subharmonic.of_locally c ?_, OAI.Analysis.Harmonic.Subharmonic.of_locally c.neg ?_, fun _ hz => (h.edge hf hz).1⟩ <;>
    rw [h.int_cl] <;> intro z hz <;> obtain ⟨t, ht, p, n⟩ := h.inland hf hz
  · exact ⟨t, ht, p⟩
  · exact ⟨t, ht, n⟩

lemma mean (h : ExteriorBallDomain s) {μ} (law : HasLaw s z μ)
    (hf : ContinuousOn f (frontier s)) :
    (∫ w, f w ∂μ) = envelope s f z := by
  obtain ⟨p, n, e⟩ := h.solve hf
  exact (integral_congr_ae (law.support.mono fun _ hw => (e hw).symm)).trans
    (law.mean p.continuousOn (p.mono subset_closure) (n.mono subset_closure))

end ExteriorBallDomain

public lemma HasLaw.integrable {μ} (law : HasLaw s z μ) (hs : ExteriorBallDomain s)
    {E : Type*} [NormedAddCommGroup E] {f : ℂ → E}
    (hf : ContinuousOn f (frontier s)) :
    Integrable f μ := by
  let := law.prob
  rw [← Measure.restrict_eq_self_of_ae_mem law.support]
  exact hf.integrableOn_compact hs.shore

public theorem perron_holds [Sail] : Perron where
  extend hs _ hf := by
    obtain ⟨p, n, e⟩ := hs.solve hf
    exact ⟨_, p.continuousOn, p.mono subset_closure, n.mono subset_closure, e⟩
  exists_law hs z hz := by
    obtain ⟨_, _, exc, -⟩ := Sail.disk _ hs z
    exact ⟨_, exc.law hz⟩
  unique hs _ _ _ law law' := by
    let := law.prob
    let := law'.prob
    exact ext_of_forall_integral_eq_of_IsFiniteMeasure (fun f =>
      (hs.mean law f.continuous.continuousOn).trans (hs.mean law' f.continuous.continuousOn).symm)
  submean hs _ hz _ law _ hf hp := by
    rw [hs.mean law (hf.mono frontier_subset_closure)]
    exact hs.le_envelope (hf.mono frontier_subset_closure)
      ⟨OAI.Analysis.Harmonic.Subharmonic.of_interior hf (by rwa [hs.int_cl]), fun _ _ => le_rfl⟩ (subset_closure hz)

/-! ## Disk realization -/

namespace ChartDisk

variable {f : ℂ → ℂ}

/-- A radial limit of the covering map has to belong to the boundary. -/
public lemma shore (h : ChartDisk s z f) (hs : IsOpen s)
    {ζ : Circle} {x} (rx : Radial f ζ x) : x ∈ frontier s := by
  refine ⟨rx.mem isClosed_closure (fun _ hw => subset_closure (h.maps hw)), ?_⟩
  intro hx
  obtain ⟨disc, U, xU, u, -, H, e⟩ :=
    (h.cover ⟨x, interior_subset hx⟩).subtypeVal_comp s hs
  let F (w : ball (0:ℂ) 1) := f w
  obtain ⟨a, ha, sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (climbs.and ((show Tendsto _ _ _ from rx).eventually (u.mem_nhds xU)))
  let P (r : Ioo a 1) : F ⁻¹' U := ⟨⟨_, rim (sub r.2).1 ζ⟩, (sub r.2).2⟩
  have pc : Continuous P := by unfold P; fun_prop
  change a < 1 at ha
  obtain ⟨b, ab, bt⟩ := exists_between ha
  let i := (H (P ⟨b, ab, bt⟩)).2
  have hi (r) : (H (P r)).2 = i :=
    (isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo).constant
      (H.continuous.comp pc).snd
  let L := comap (Subtype.val : Ioo a 1 → ℝ) (𝓝[<] 1)
  have tv : Tendsto Subtype.val L (𝓝[<] 1) := tendsto_comap
  have : L.NeBot := comap_neBot fun t ht => by
    obtain ⟨r, hr, rt⟩ := Filter.nonempty_of_mem (inter_mem (Ioo_mem_nhdsLT ha) ht)
    exact ⟨⟨r, hr⟩, rt⟩
  let Q := H.symm (⟨x, xU⟩, i)
  have tp : Tendsto P L (𝓝 Q) := by
    apply H.isInducing.tendsto_nhds_iff.mpr
    rw [show H Q = (⟨x, xU⟩, i) from H.apply_symm_apply _]
    change Tendsto (fun r => ((H (P r)).1, (H (P r)).2)) _ _
    refine Tendsto.prodMk_nhds (tendsto_subtype_rng.mpr ?_) (tendsto_const_nhds.congr fun r => (hi r).symm)
    exact ((show Tendsto _ _ _ from rx).comp tv).congr (fun r => (e (P r)).symm)
  have val := tendsto_subtype_rng.mp (tendsto_subtype_rng.mp tp)
  have eq := tendsto_nhds_unique val
    (((approaches ζ).mono_right nhdsWithin_le_nhds).comp tv)
  have sm : (ζ:ℂ) ∈ ball 0 1 := eq ▸ Q.1.property
  simp at sm

public lemma excursion (h : ChartDisk s z f) (hs : ExteriorBallDomain s) :
    ∃ b, Excursion s z f b := by
  obtain ⟨b, tr⟩ := fatou_bounded h.holo (hs.bounded.subset h.maps.image_subset)
  have me := (radial_meas h.holo.continuousOn tr.radial).aemeasurable
  have zs : z ∈ s := h.center ▸ h.maps (mem_ball_self zero_lt_one)
  refine ⟨b, tr, h.holo, h.center, me, fun _ => ?_, fun n => (n zs).elim⟩
  let μ := circleMeasure.map b
  have : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have supp : ∀ᵐ x ∂μ, x ∈ frontier s :=
    (ae_map_iff me isClosed_frontier.measurableSet).mpr
      (tr.radial.mono fun _ => h.shore hs.isOpen)
  have sub {g : ℂ → ℝ} (gc : ContinuousOn g (closure s)) (gp : OAI.Analysis.Harmonic.Subharmonic g s) :
      g z ≤ ∫ w, g w ∂μ := by
    have gi : Integrable g μ := by
      rw [← Measure.restrict_eq_self_of_ae_mem supp]
      exact (gc.mono frontier_subset_closure).integrableOn_compact hs.shore
    unfold μ
    rw [integral_map me gi.1, ← h.center]
    refine Trace.mean (u := g ∘ f) ⟨?_, ?_⟩
      (gp.comp_analytic (h.holo.analyticOnNhd isOpen_ball) h.maps)
    · refine (hs.compact.image_of_continuousOn gc).isBounded.subset ?_
      rintro _ ⟨x, hx, rfl⟩; exact mem_image_of_mem g (subset_closure (h.maps hx))
    · filter_upwards [tr.radial] with ζ hx
      have hw := frontier_subset_closure (h.shore hs.isOpen hx)
      exact (gc _ hw).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hx, climbs.mono fun _ hr => subset_closure (h.maps (rim hr ζ))⟩)
  refine ⟨this, supp, fun {g} gc gp gn => le_antisymm ?_ (sub gc gp)⟩
  simpa only [Pi.neg_apply, integral_neg, neg_le_neg_iff] using sub (g := -g) gc.neg gn

end ChartDisk
end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

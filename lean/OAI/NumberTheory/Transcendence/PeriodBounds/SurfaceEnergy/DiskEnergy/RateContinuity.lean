module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.BoundaryRates
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.BoundaryFlux

/-! # Continuity via comparison -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

universe u
variable {ι : Type} {P : ι → Port S} {X : Type u} [MetricSpace X] [WSpace X] [Space X]
  [CompleteSpace X] [DiskSpace X]
  {a b : ι → X} {f : S → X} {h C D : ℝ}

lemma Harbor.collar (H : Harbor.{u} P h C) (hf : Filled P a f)
    (ha : ∀ i j, dist (a i) (a j) ≤ D)
    (i : ι) {r} (hr : r ∈ Icc 0 h) {x : S} (hx : x ∈ ((P i).add r).disk) :
    dist (f x) (a i) ≤ C * D * r := by
  have nn : 0 ≤ C * D := mul_nonneg H.pos.le (dist_nonneg.trans (ha i i))
  by_cases hi : x ∈ (P i).core
  · rw [hf.eq i ((P i).core_subset_disk hi), dist_self]
    exact mul_nonneg nn hr.1
  obtain ⟨t, ht, z, rfl⟩ := (Port.sound_mono _ (H.width i).sound hr.2).exists_read hr.1 hx hi
  exact (H.calm.ordinary hf ha i ⟨ht.1,ht.2.trans hr.2⟩ z).1.trans
    (mul_le_mul_of_nonneg_left ht.2 nn)

variable [IsSurface S] [CompactSpace S] [Finite ι] [MeromorphicJets.ImmersionExistence] [Nonempty X]

omit [MeromorphicJets.ImmersionExistence] in
lemma Harbor.compare (H : Harbor.{u} P h C) {r : ι → ℝ}
    (G : Harbor.{u} (widen P r) h C) (ha : ∀ i j, dist (a i) (a j) ≤ D)
    {s : ℝ} (hs : s ≤ h) (hr : ∀ i, |r i| ≤ s)
    {x : S} (hx : x ∈ bay P) :
    dist (SurfaceEnergy.fill P a x) (SurfaceEnergy.fill (widen P r) a x) ≤ C * D * s := by
  let Q := widen P fun i => max 0 (r i)
  have qp (i) : (P i).disk ⊆ (Q i).disk := (P i).disk_subset_add (le_max_left ..)
  have qr (i) : (widen P r i).disk ⊆ (Q i).disk := (P i).disk_mono (le_max_right ..)
  have hp := H.legal.filled a
  have hg := G.legal.filled a
  have q : Legal Q := H.outer.puff_widen fun i =>
    max_le H.wide.le ((le_abs_self _).trans ((hr i).trans hs))
  have sh := (hp.weakHarmonic.mono (s' := ocean Q) fun _ h =>
    mem_ocean.mpr fun i hi => mem_ocean.mp h i (qp i hi)).sh_dist
    (hg.weakHarmonic.mono fun _ h => mem_ocean.mpr fun i hi => mem_ocean.mp h i (qr i hi))
  refine sh.le_ocean q (hp.continuous.dist hg.continuous) (fun i y hy => ?_) x hx
  have rs : s ∈ Icc 0 h := ⟨(abs_nonneg _).trans (hr i),hs⟩
  change y ∈ ((P i).add (max 0 (r i))).disk at hy
  rcases le_total 0 (r i) with h|h
  · rw [max_eq_right h] at hy
    rw [hg.eq i hy]
    exact H.collar hp ha i rs ((P i).disk_mono (abs_le.mp (hr i)).2 hy)
  · rw [max_eq_left h,Port.add_zero] at hy
    rw [hp.eq i hy, dist_comm]
    apply G.collar hg ha i rs
    rw [widen_apply, Port.add_add]
    exact (P i).disk_subset_add (by linarith [(abs_le.mp (hr i)).1]) hy

lemma solution_cont (hp : Legal P) (a : ι → X) (x : S) (hx : x ∈ bay P) :
    ContinuousAt (fun p => SurfaceEnergy.fill (widen P p.1) p.2.1 p.2.2) (0,a,x) := by
  simp only [ContinuousAt,widen_zero]
  apply (((hp.filled a).continuous.comp (continuous_snd.comp continuous_snd)).tendsto
    (0,a,x)).congr_dist
  obtain ⟨h,C,hh,hc,R⟩ := hp.harbors.{u}
  have H : Harbor.{u} P h C := by simpa using R 0 (fun _ => by simpa using hh.le)
  obtain ⟨D,hD,d⟩ := diameter_bound a
  let := Fintype.ofFinite ι
  have e : Continuous (fun p : (ι → ℝ) × (ι → X) × S =>
    C*D*‖p.1‖ + dist a p.2.1) := by fun_prop
  have l := e.tendsto (0,a,x)
  simp only [norm_zero,dist_self,mul_zero,add_zero] at l
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ l
  filter_upwards [((continuous_snd.comp continuous_snd).tendsto _).eventually
    (eventually_mem_set.mpr ((bay_clopen P).isOpen.mem_nhds hx)),
    (continuous_fst.norm.tendsto _).eventually_le_const (by simpa using hh)]
    with p hx hp
  have g := R p.1 (fun i => (norm_le_pi_norm _ i).trans hp)
  exact (dist_triangle _ _ _).trans (add_le_add
    (H.compare g d hp (norm_le_pi_norm p.1) hx)
    ((g.legal.filled a).dist_le g.legal (g.legal.filled _) (dist_le_pi_dist _ _) _ hx))

def speedQuotient (P : ι → Port S) (a : ι → X) (i : ι) (z : Circle) (t : ℝ) :=
  dist (a i) (SurfaceEnergy.fill P a ((P i).read t z)) / t

open Tangent in
theorem Harbor.speedQuotient_error (H : Harbor.{u} P h C)
    (ha : ∀ i j, dist (a i) (a j) ≤ D) (i : ι) (z : Circle) {t : ℝ} (ht : t ∈ Ioc 0 h) :
    dist (rpm P a i z) (speedQuotient P a i z t) ≤ C * D * t := by
  have hf := H.legal.filled a
  rw [rpm,(hf.land H.legal i).speed_eq,speedQuotient, ← size_log (a i), ← inv_mul_eq_div,
      ← size_scale _ (inv_nonneg.mpr ht.1.le), size, size, dist_comm 0, dist_comm 0, Real.dist_eq]
  exact (abs_dist_sub_le ..).trans (H.calm.normal_error H.wide hf ha i ht z)

lemma boundarySpeed_tendsto {κ : Type*} {l : Filter κ} {g : κ → ℝ} (hp : Legal P)
    {i : ι} {z : Circle} (M : ℝ)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ b : κ → ℝ, Tendsto b l (𝓝 (speedQuotient P a i z t)) ∧
      ∀ᶠ k in l, dist (g k) (b k) ≤ M*t) :
    Tendsto g l (𝓝 (rpm P a i z)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hc : Tendsto (speedQuotient P a i z) (𝓝[>] 0) (𝓝 (rpm P a i z)) :=
    ((hp.filled a).land hp i).speed_limit z
  have k := (hc.dist (tendsto_const_nhds (x := rpm P a i z))).add
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.const_mul M))
  obtain ⟨t,⟨b,hb,db⟩,ht⟩ := (h.and (k.eventually_lt_const (by simpa using he))).exists
  filter_upwards [db, ((hb.dist tendsto_const_nhds).add_const _).eventually_lt_const ht]
    with j db hj
  exact (dist_triangle _ _ _).trans_lt ((add_le_add_left db _).trans_lt ((add_comm ..).trans_lt hj))

theorem boundarySpeed_cont (hp : Legal P) (a : ι → X) (i : ι) (z : Circle) :
    ContinuousAt (fun p => rpm (widen P p.1) p.2.1 i p.2.2) (0,a,z) := by
  obtain ⟨h,C,hh,-,R⟩ := hp.harbors.{u}
  have H : Harbor.{u} P h C := by simpa using R 0 (fun _ => by simpa using hh.le)
  obtain ⟨D,-,d⟩ := diameter_bound a
  simp only [ContinuousAt, widen_zero]
  let o : (ι → ℝ) × (ι → X) × Circle := (0,a,z)
  let l := 𝓝 o
  have hr (j) : Tendsto (fun p => p.1 j) l (𝓝 0) :=
    ((continuous_apply j).comp continuous_fst).tendsto o
  have hb : Tendsto (fun p => p.2.1) l (𝓝 a) :=
    (continuous_fst.comp continuous_snd).tendsto o
  have ha := tendsto_pi_nhds.mp hb
  apply boundarySpeed_tendsto hp (C*(D+1))
  filter_upwards [Ioc_mem_nhdsGT hh] with t ht
  refine ⟨fun p => speedQuotient (widen P p.1) p.2.1 i p.2.2 t, ?_, ?_⟩
  · apply Filter.Tendsto.div_const
    apply (ha i).dist
    simp_rw [widen_apply, Port.read_add]
    have r := (hr i).add_const t
    rw [zero_add] at r
    have v := (((H.width i).mono ht.1 ht.2).sound.continuousAt_read z).tendsto.comp
      (r.prodMk_nhds ((continuous_snd.comp continuous_snd).tendsto o))
    simpa only [widen_zero,Function.comp_def,Function.uncurry,l] using
      (solution_cont hp a _ ((H.width i).read_bay ht.2 z)).tendsto.comp
        ((continuous_fst.tendsto o).prodMk_nhds (hb.prodMk_nhds v))
  · have e : ∀ᶠ p in l, ∀ i, |p.1 i| ≤ h :=
      eventually_all.mpr fun i => (hr i).abs.eventually_le_const (by simpa)
    have b : ∀ᶠ p in l, ∀ i j, dist (p.2.1 i) (p.2.1 j) ≤ D+1 :=
      eventually_all.mpr fun i => eventually_all.mpr fun j =>
        ((ha i).dist (ha j)).eventually_le_const ((d i j).trans_lt (lt_add_one _))
    exact (e.and b).mono fun p h => (R p.1 h.1).speedQuotient_error h.2 i p.2.2 ht

theorem boundaryRate_cont (hp : Legal P) (a : ι → X) (i : ι) :
    ContinuousAt (fun p => boundaryRate (widen P p.1) p.2 i) (0,a) := by
  obtain ⟨h, C, hh, _, R⟩ := hp.harbors.{u}
  obtain ⟨D,-,d⟩ := diameter_bound a
  let o : (ι → ℝ) × (ι → X) := (0,a)
  have e : ∀ᶠ p in 𝓝 o, Harbor.{u} (widen P p.1) h C :=
    (eventually_all.mpr fun j =>
      (((continuous_apply j).comp continuous_fst).tendsto o).abs.eventually_le_const
        (by simpa [o] using hh)).mono fun p hp => R _ hp
  have ha := tendsto_pi_nhds.mp (continuous_snd.tendsto o)
  have b : ∀ᶠ p in 𝓝 o, ∀ i j, dist (p.2 i) (p.2 j) ≤ D+1 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      ((ha i).dist (ha j)).eventually_le_const ((d i j).trans_lt (lt_add_one _))
  unfold boundaryRate
  refine continuousAt_const.mul (continuousAt_of_dominated ?_ ?_
    (integrable_const ((C*(D+1))^2)) (.of_forall fun z => ?_))
  · exact e.mono fun p H => (loop_integrable
      (((H.legal.filled p.2).land H.legal i).speed_continuous.pow 2)).aestronglyMeasurable
  · refine (e.and b).mono fun p ⟨H,d⟩ => .of_forall fun z => ?_
    apply le_of_tendsto
      (((((H.legal.filled p.2).land H.legal i).speed_limit z).pow 2).norm)
    filter_upwards [Ioc_mem_nhdsGT hh] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (div_nonneg dist_nonneg ht.1.le) ((div_le_iff₀ ht.1).mpr ?_) _
    exact (dist_comm ..).le.trans (H.calm.ordinary
      (H.legal.filled p.2) d i (Ioc_subset_Icc_self ht) z).1
  · exact ((boundarySpeed_cont hp a i z).tendsto.comp ((continuous_fst.tendsto o).prodMk_nhds
      ((continuous_snd.tendsto o).prodMk_nhds tendsto_const_nhds))).pow 2

theorem Whirl.of_prerequisites : Whirl.{u} where
  motion {_} _ _ _ _ {_} _ {_} hp {_} _ _ _ _ _ _ a := ⟨solution_cont hp a, boundarySpeed_cont hp a, boundaryRate_cont hp a⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

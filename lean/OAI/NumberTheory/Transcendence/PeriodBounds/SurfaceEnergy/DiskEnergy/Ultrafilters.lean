module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Stability
import OAI.NumberTheory.Transcendence.Schanuel.CAT.LoopApprox

/-!
# Arbitrary ultrafilters

We need passage to `UL` without freeness (countable incompleteness).
Completeness of the factors lets us use a lifting argument
via rapidly Cauchy sequences corrected to be pointwise rapidly Cauchy.

Adaptations/credit: this file adapts prior modules of this project,
`Schanuel.CAT.PointedLimit`, `Schanuel.CAT.LimitGeometry`, `Schanuel.CAT.LimitCenters` and `Schanuel.CAT.LimitDisks`. We modify the
approach to keep rapid approximation at all times on each factor
(no reindexing), for completeness and the analogous continuous lifting
passage. The center construction and disk argument are almost unchanged.
For credits including Apache 2.0 sources of prior adaptations, see Basic
(completeness via diagonal etc.).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

namespace Ultrafilters
open UL

variable {ι : Type*} {U : Ultrafilter ι}
    {X : ι → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}

section

variable [∀ i, CompleteSpace (X i)]

lemma rapid {g : ℕ → ∀ i, X i} {l : Filter ι}
    (h : ∀ n, ∀ᶠ i in l, dist (g n i) (g (n+1) i) ≤ (1/2)^n) :
    ∃ x : ∀ i, X i, ∀ n, ∀ᶠ i in l, dist (g n i) (x i) ≤ 2 * (1/2)^n := by
  let a (i) := Nat.rec (motive := fun _ => X i) (g 0 i) fun n x =>
    if dist x (g (n+1) i) ≤ (1/2)^n then g (n+1) i else x
  have agree (n : ℕ) : ∀ᶠ i in l, a i n = g n i := by
    induction n with
    | zero => exact .of_forall fun _ => rfl
    | succ n ih =>
      filter_upwards [ih, h n] with i hi hd
      rw [← hi] at hd
      exact ite_eq_left hd
  have step (i n) : dist (a i n) (a i (n+1)) ≤ 1 * (1/2)^n := by
    change dist _ (if dist (a i n) _ ≤ _ then _ else _) ≤ _
    rw [one_mul]
    split
    · assumption
    · rw [dist_self]; positivity
  choose x hx using fun i => cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ (by norm_num) (step i))
  exact ⟨x, fun n => (agree n).mono fun i hi => by
    rw [← hi]
    convert dist_le_of_le_geometric_of_tendsto _ _ (by norm_num) (step i) (hx i) n using 1
    ring⟩

lemma rate : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma complete : CompleteSpace (UL U o) := by
  apply complete_of_convergent_controlled_sequences (fun n => (1/2)^n) (by intro n; positivity)
  intro a ha
  obtain ⟨x, hx⟩ := rapid (l := ↑U) (g := fun n => (a n).rep) fun n =>
    (((a n).lim_rep.dist (a (n+1)).lim_rep).eventually_lt_const
      (ha n n (n+1) le_rfl (Nat.le_succ _))).mono fun _ h => h.le
  obtain ⟨b, hb⟩ := ((show Near U _ x from ⟨_, hx 0⟩).symm.trans (a 0).lim_rep.bounded).lim
  refine ⟨b, tendsto_iff_dist_tendsto_zero.mpr <|
    squeeze_zero (fun _ => dist_nonneg)
      (fun n => le_of_tendsto ((a n).lim_rep.dist hb) (hx n)) ?_⟩
  simpa using rate.const_mul 2

variable [∀ i, Space (X i)]

lemma lift {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K] (a : C(K, UL U o)) :
    ∃ x : ∀ i, C(K, X i), LimC (fun i => x i) a := by
  refine patch_closed (S := {a : C(K, UL U o) | ∃ x : ∀ i, C(K, X i), LimC (fun i => x i) a})
    ?_ ?_ a ?_
  · rintro u ⟨x, hx⟩ v ⟨y, hy⟩ t
    exact ⟨fun i => patch (x i) (y i) t,
      fun _ k hk => (hx hk).chord (hy hk) ((t.continuous.tendsto k).comp hk)⟩
  · apply isClosed_of_closure_subset
    intro b hb
    choose c liftC dc using fun n : ℕ => mem_closure_iff.mp hb ((1/2)^n / 2) (by positivity)
    choose x hx using liftC
    obtain ⟨y, hy⟩ := rapid (g := x) (l := ↑U) fun n => by
      have hc : dist (c n) (c (n+1)) < (1/2)^n := by
        rw [dist_comm]
        refine (dist_triangle _ b _).trans_lt ?_
        rw [dist_comm _ b]
        have np := dc (n+1)
        rw [pow_succ] at np
        linarith [dc n, dist_nonneg (x := b) (y := c n)]
      exact ((hx n).eventually_lt (hx (n+1)) fun t =>
        (ContinuousMap.dist_apply_le_dist t).trans_lt hc).mono fun i hi =>
        ((ContinuousMap.dist_lt_iff (by positivity)).mpr hi).le
    refine ⟨y, fun s t ht => (b t).lim_rep.congr_dist (Metric.tendsto_nhds.mpr fun ε he => ?_)⟩
    obtain ⟨n, hn⟩ := (rate.eventually_lt_const (show 0 < ε/3 by positivity)).exists
    filter_upwards [hy n, ((b t).lim_rep.dist (hx n ht)).eventually_lt_const
      ((ContinuousMap.dist_apply_le_dist t).trans_lt (dc n))] with i hi hi'
    rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg]
    apply (dist_triangle _ ((x n i) (s i)) _).trans_lt
    exact (add_lt_add_of_lt_of_le hi' ((ContinuousMap.dist_apply_le_dist _).trans hi)).trans
      (by linarith)
  · intro z
    exact ⟨fun i => ContinuousMap.const _ _, (a z).lim_rep.limC_const⟩

variable [∀ i, WSpace (X i)]

lemma exists_keeper (a : C(Circle, UL U o)) :
    ∃ p : UL U o, ∀ u : ∀ i, C(Circle, X i), LimC (fun i => u i) a →
      Lim (fun i => wCenter (u i)) p := by
  obtain ⟨v, hv⟩ := lift a
  obtain ⟨p, hp⟩ := (near_wCenter hv).lim
  refine ⟨p, fun u hu => ?_⟩
  obtain ⟨q, hq⟩ := (near_wCenter hu).lim
  have he : p = q := by
    simpa using estimate_wCenter hv hu hp hq
  rwa [he]

@[implicit_reducible] def space : WSpace (UL U o) where
  wCenter a := (exists_keeper a).choose
  wCenter_const p := by
    have h := (exists_keeper (ContinuousMap.const _ p)).choose_spec
      (fun i => ContinuousMap.const _ (p.rep i)) p.lim_rep.limC_const
    simp only [wCenter_const] at h
    exact h.unique p.lim_rep
  dist_wCenter_le a b := by
    obtain ⟨u, hu⟩ := lift a
    obtain ⟨v, hv⟩ := lift b
    exact estimate_wCenter hu hv
      ((exists_keeper a).choose_spec u hu) ((exists_keeper b).choose_spec v hv)

lemma agree : ∃ _ : WSpace (UL U o), Agrees U o :=
  ⟨space, fun h => (exists_keeper _).choose_spec _ h⟩

end

open InnerProductSpace

variable [∀ i, WSpace (X i)] [WSpace (UL U o)]

/-- Passing W-holomorphy to the limit via continuous convergence. -/
theorem wHolo (hw : Agrees U o) {s : Set ℂ} {u : ∀ i, ℂ → X i} {a : ℂ → UL U o}
    (h : LimC (fun i => s.domRestrict (u i)) (s.domRestrict a))
    (hc : ContinuousOn a s) (hu : ∀ i, WHolo (u i) s) :
    WHolo a s where
  continuousOn := hc
  center φ hφ hs b hb := by
    let g : Circle → s := fun z => ⟨φ z, hs (sphere_subset_closedBall z.property)⟩
    have hg : Continuous g :=
      (hφ.1.comp_continuous continuous_subtype_val (fun z : Circle =>
        sphere_subset_closedBall z.property)).subtype_mk _
    let v (i) : C(Circle, X i) := ⟨_,
      (continuousOn_iff_continuous_domRestrict.mp (hu i).continuousOn).comp hg⟩
    have hv : LimC (fun i => v i) b := by
      rw [show ⇑b = s.domRestrict a ∘ g from funext hb]
      exact h.comp hg
    exact ((hw hv).congr (Eventually.of_forall fun i =>
      (hu i).center φ hφ hs (v i) (fun _ => rfl))).unique
      (h.point ⟨_, hs (mem_closedBall_self zero_le_one)⟩)

variable [∀ i, DiskSpace (X i)]

local notation "D" => closedBall (0 : ℂ) 1
local notation "B" => ball (0 : ℂ) 1

variable {u : ∀ i, C(Circle, X i)} {a : C(Circle, UL U o)}

private lemma boundary (h : LimC (fun i => u i) a)
    (r : ι → D) (t : Circle) (hr : Tendsto (fun i => (r i : ℂ)) U (𝓝 t)) :
    Lim (fun i => CAT.fill (u i) (r i)) (a t) := by
  let g := fun z => dist (a t) (CAT.fill a z)
  have hg : ContinuousOn g (sphere 0 1) :=
    fun _ hz => tendsto_const_nhds.dist ((continuousOn_fill a).mono sphere_subset_closedBall _ hz)
  apply (h.point t).congr_dist
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨p, hp, hp'⟩ := OAI.Analysis.Harmonic.poisson.exists_analytic zero_lt_one hg hε
  have hdom : ∀ᶠ i in (U : Filter ι), ∀ z : Circle,
      dist (u i t) (CAT.fill (u i) z) ≤ (p z).re :=
    compact_test fun s z hz => by
      simp_rw [fill_circle]
      have hpz : Tendsto (fun i => (p (s i)).re) U (𝓝 (p z).re) :=
        Complex.continuous_re.continuousAt.tendsto.comp <|
          (hp _ (sphere_subset_closedBall z.property)).continuousAt.tendsto.comp
            ((continuous_subtype_val.tendsto z).comp hz)
      exact (((h.point t).dist (h hz)).eventually_lt hpz
        (by simpa [g] using (hp' z z.property).1)).mono fun _ => le_of_lt

  have hpr : Tendsto (fun i => (p (r i)).re) U (𝓝 (p t).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp <|
      (hp _ (sphere_subset_closedBall t.property)).continuousAt.tendsto.comp hr
  have hpt : (p t).re < ε := by simpa [g] using (hp' t t.property).2
  filter_upwards [hdom, hpr.eventually_lt_const hpt] with i hi hl
  rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg]
  exact (((WHolo.const (u i t) D).psh_dist (wholo_fill (u i))).le_analytic zero_lt_one hp
    (fun z hz => hi ⟨z, hz⟩) _ (r i).property).trans_lt hl

theorem fill_lim (hw : Agrees U o) (h : LimC (fun i => u i) a) :
    LimC (fun i => (D).domRestrict (CAT.fill (u i))) ((D).domRestrict (CAT.fill a)) := by
  classical
  rintro r ⟨t, ht⟩ hr
  have hr' := (continuous_subtype_val.tendsto _).comp hr
  change Lim (fun i => CAT.fill (u i) (r i)) (CAT.fill a t)
  rcases disk_cases ht with htb|⟨w, rfl⟩
  · let s : ι → B := fun i =>
      if h : (r i : ℂ) ∈ B then ⟨r i, h⟩ else ⟨t, htb⟩
    have hrs : ∀ᶠ i in (U : Filter ι), (r i : ℂ) = s i := by
      filter_upwards [hr'.eventually (isOpen_ball.mem_nhds htb)] with i hi
      rw [show s i = ⟨_, hi⟩ from dite_eq_left hi]
      rfl
    have hs : Tendsto s U (𝓝 ⟨t, htb⟩) := tendsto_subtype_rng.mpr (hr'.congr' hrs)
    have hv : LimC (fun i => ((u i).comp (OAI.Analysis.Harmonic.discMove.circle _ (s i).property)))
        (a.comp (OAI.Analysis.Harmonic.discMove.circle t htb)) :=
      fun _ _ hw => h
        (((OAI.Analysis.Harmonic.discMove.continuous_circle.tendsto _).comp hs).eval hw)
    rw [fill_eq htb]
    exact (hw hv).congr <| hrs.mono fun i hi => by
      rw [hi, fill_eq (s i).property]
  · rw [fill_circle]
    exact boundary h r w hr'

lemma disk [∀ i, CompleteSpace (X i)] [∀ i, Space (X i)] (hw : Agrees U o) :
    DiskSpace (UL U o) :=
  DiskSpace.iff.mpr fun a => by
    obtain ⟨u, hu⟩ := lift a
    exact wHolo hw (fill_lim hw hu) (continuousOn_fill a) fun i => wholo_fill (u i)

end Ultrafilters
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

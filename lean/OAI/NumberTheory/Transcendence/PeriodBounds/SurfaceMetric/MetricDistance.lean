module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Lipschitz
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskStretch

/-!
# Distance estimates in gowns

The intrinsic extended distance has locally sharp upper and lower bounds in tiles.
We work here on the extended side; packaging the compatible metrics follows later.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Topology Filter Set MeasureTheory
open scoped UpperHalfPlane ENNReal Manifold

namespace ConformalMetric

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
variable (g : ConformalMetric S)

open Metric

section Lip

variable {X : Type*} [PseudoMetricSpace X] {f : S → X} {L : ℝ}

omit [IsSurface S] in
/-- A bound in one tile suffices. -/
theorem lipAt_iff (c : Tile S) {z} (hz : z ∈ c.source) :
    g.LipAt f (c z) L ↔ Pitch (f ∘ c) z (L * g.stretch c z) := by
  refine ⟨fun h => h c hz rfl, fun h d w hw he => ?_⟩
  have ht : d w ∈ c.target := he ▸ c.map_source hz
  rw [g.compat d c hw ht, ← mul_assoc]
  let p := c.symm ∘ d
  have ha := d.analytic_change c hw ht
  have hz' : p w = z := (congrArg _ he).trans (c.left_inv hz)
  have h' : Pitch (f ∘ c) (p w) (L * g.stretch c (p w)) := by rwa [hz']
  exact (h'.chain (pitch_of_strict ha.hasStrictDerivAt) (pitch_nonneg h')).of_eq <|
    ((d.continuousAt hw).eventually (c.eventually_right_inverse ht)).mono fun _ e => congrArg f e

variable {g}

theorem LipAt.pitch {p : ℂ → S} {z} (h : g.LipAt f (p z) L) (hp : HolAt p z) :
    Pitch (f ∘ p) z (L * g.speed p z) := by
  obtain ⟨c, hc⟩ : ∃ c : Tile S, p z ∈ c.target := ⟨_, Tile.mem_here _⟩
  have q := (g.lipAt_iff c (c.map_target hc)).mp
    (show g.LipAt f _ L by rwa [c.right_inv hc])
  have ha := holAt_iff_analyticAt.mp ((c.hol_symm hc).comp z hp)
  rw [g.speed_eq hp c hc, ← mul_assoc]
  exact (q.chain (f := c.symm ∘ p) (pitch_of_strict ha.hasStrictDerivAt) (pitch_nonneg q)).of_eq <|
    (hp.continuousAt.eventually (c.eventually_right_inverse hc)).mono fun _ e => congrArg f e

omit [IsSurface S] in
theorem LipAt.pitch_tile (c : Tile S) {z} (hz : z ∈ c.source) (h : g.LipAt f (c z) L) :
    Pitch (f ∘ c) z (L * g.stretch c z) :=
  h c hz rfl

variable {x : S}

theorem LipAt.mono (h : g.LipAt f x L) {K} (he : L ≤ K) : g.LipAt f x K := by
  obtain ⟨c,hc,rfl⟩ := Tile.exists_center x
  exact (g.lipAt_iff c hc).mpr ((h.pitch_tile c hc).mono
    (mul_le_mul_of_nonneg_right he (g.pos c hc).le))

theorem LipAt.nonneg (h : g.LipAt f x L) : 0 ≤ L := by
  obtain ⟨c,hc,rfl⟩ := Tile.exists_center x
  exact nonneg_of_mul_nonneg_left (pitch_nonneg (h.pitch_tile c hc)) (g.pos c hc)

theorem LipAt.continuousAt (h : g.LipAt f x L) : ContinuousAt f x := by
  obtain ⟨c,hc,rfl⟩ := Tile.exists_center x
  unfold ContinuousAt
  rw [← c.map_nhds_eq hc, tendsto_map'_iff]
  exact (h.pitch_tile c hc).continuousAt

end Lip

section
omit [IsSurface S]

@[simp] theorem ed_self (x : S) : g.ed x x = 0 := by simp [ed]

theorem ed_comm (x y : S) : g.ed x y = g.ed y x := by
  unfold ed
  congr 1
  ext f
  rw [edist_comm]

theorem le_ed {f : S → ℝ} (h : ∀ z, g.LipAt f z 1) (x y) :
    edist (f x) (f y) ≤ g.ed x y :=
  le_iSup₂_of_le f h le_rfl

theorem ed_triangle (x y z : S) : g.ed x z ≤ g.ed x y + g.ed y z :=
  iSup₂_le fun f hf =>
    (edist_triangle (f x) (f y) (f z)).trans (add_le_add (g.le_ed hf ..) (g.le_ed hf ..))

end

/-- CurvePeriods upper bound in a holomorphic disk. -/
theorem ed_le {f : ℂ → S} {s} (hs : Convex ℝ s) (hf : ∀ z ∈ s, HolAt f z)
    {R} (hR : ∀ z ∈ s, g.speed f z ≤ R) {a b} (ha : a ∈ s) (hb : b ∈ s) :
    g.ed (f a) (f b) ≤ ENNReal.ofReal (R * dist a b) := by
  refine iSup₂_le fun p hp => ?_
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  exact dist_le_of_pitch (f := p ∘ f) hs (fun z hz =>
    ((hp _).pitch (hf z hz)).mono (by simpa using hR z hz)) ha hb

theorem ed_le_tile (c : Tile S) {s : Set ℂ} (hs : Convex ℝ s) (hs' : s ⊆ c.source)
    {R} (hR : ∀ z ∈ s, g.stretch c z ≤ R) {a b} (ha : a ∈ s) (hb : b ∈ s) :
    g.ed (c a) (c b) ≤ ENNReal.ofReal (R * dist a b) :=
  g.ed_le hs (fun _ hz => c.hol (hs' hz)) (fun z hz => by
    rw [speed_stretch _ _ (hs' hz)]
    exact hR z hz) ha hb

theorem ed_upper (c : Tile S) {z} (hz : z ∈ c.source) {R} (hR : g.stretch c z < R) :
    ∀ᶠ p in 𝓝 (z,z), g.ed (c p.1) (c p.2) ≤ ENNReal.ofReal (R * dist p.1 p.2) := by
  have hx := c.open_source.mem_nhds hz
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp <| inter_mem hx
    (((g.smooth c).continuousOn.continuousAt hx) (gt_mem_nhds hR))
  filter_upwards [continuous_fst.continuousAt (ball_mem_nhds z hr),
    continuous_snd.continuousAt (ball_mem_nhds z hr)] with p hp hq
  exact g.ed_le_tile c (convex_ball z r) (fun _ hz => (h hz).1)
    (fun _ hz => le_of_lt (h hz).2) hp hq

/-- Cost of exiting an inner closed disk. -/
theorem ed_escape (c : Tile S) {z r} (hr : 0 < r) (hs : closedBall z r ⊆ c.source)
    {m} (hm : 0 ≤ m) (hlo : ∀ w ∈ closedBall z r, m ≤ g.stretch c w)
    {x} (hx : x ∉ c '' ball z r) :
    ENNReal.ofReal (m * r) ≤ g.ed (c z) x := by
  classical
  let f (y : S) := if y ∈ c.target then m * min (dist (c.symm y) z) r else m*r
  have fin (w) (hw : w ∈ c.source) : f (c w) = m * min (dist w z) r := by
    simp [f, c.map_source hw, c.left_inv hw]
  have fout (y) (hy : y ∉ c '' ball z r) : f y = m * r := by
    by_cases h : y ∈ c.target
    · have w : r ≤ dist (c.symm y) z :=
        not_lt.mp fun h' => hy ⟨_, h', c.right_inv h⟩
      simp only [f, ite_eq_left h, min_eq_right w]
    · exact ite_eq_right h
  have hf (y) : g.LipAt f y 1 := by
    by_cases h : y ∈ c '' closedBall z r
    · obtain ⟨w,hw,rfl⟩ := h
      rw [lipAt_iff g c (hs hw), one_mul]
      refine Tilt.mono ?_ (hlo w hw)
      refine Tilt.of_le ?_ (fun _ => dist_nonneg)
      have hn := c.open_source.mem_nhds (hs hw)
      filter_upwards [continuous_fst.continuousAt hn, continuous_snd.continuousAt hn] with p hp hq
      simp only [Function.comp_apply, Real.dist_eq]
      rw [fin _ hp, fin _ hq, ← mul_sub, abs_mul, abs_of_nonneg hm]
      gcongr
      exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (abs_dist_sub_le _ _ _) (by simp))
    · have HC := ((isCompact_closedBall z r).image_of_continuousOn
        (c.continuousOn.mono hs)).isClosed
      obtain ⟨d,hd,rfl⟩ := Tile.exists_center y
      rw [lipAt_iff g d hd, one_mul]
      refine Tilt.mono ((pitch_const (m*r) 0).of_eq ?_) (g.pos d hd).le
      filter_upwards [(d.continuousAt hd).eventually (HC.isOpen_compl.eventually_mem h)]
        with a ha
      exact (fout (d a) fun e => ha (image_mono ball_subset_closedBall e)).symm
  have h := g.le_ed hf (c z) x
  rwa [fin z (hs (mem_closedBall_self hr.le)), dist_self, min_eq_left hr.le,
    mul_zero, fout _ hx, edist_dist, dist_zero_left, Real.norm_of_nonneg (by positivity)] at h

theorem ed_lower (c : Tile S) {z} (hz : z ∈ c.source) {m} (hm : m < g.stretch c z) :
    ∀ᶠ p in 𝓝 (z,z), ENNReal.ofReal (m * dist p.1 p.2) ≤ g.ed (c p.1) (c p.2) := by
  by_cases hmp : 0 ≤ m
  swap
  · exact Eventually.of_forall fun p => by
      rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
        (le_of_not_ge hmp) dist_nonneg)]
      exact zero_le
  have hs := c.open_source.mem_nhds hz
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp <| inter_mem hs
    ((g.smooth c).continuousOn.continuousAt hs (lt_mem_nhds hm))
  have hn := ball_mem_nhds z (show 0 < r/3 by positivity)
  filter_upwards [continuous_fst.continuousAt hn, continuous_snd.continuousAt hn] with ⟨a,b⟩ ha hb
  change dist a z < r/3 at ha
  change dist b z < r/3 at hb
  obtain rfl|hne := eq_or_ne a b
  · simp
  have sub : closedBall a (dist a b) ⊆ ball z r := by
    intro p hp
    rw [mem_closedBall] at hp
    rw [mem_ball]
    linarith [dist_triangle p a z, dist_triangle_right a b z]
  refine g.ed_escape c (dist_pos.mpr hne) (fun _ e => (h (sub e)).1) hmp
    (fun _ e => le_of_lt (h (sub e)).2) ?_
  rintro ⟨w,hw,he⟩
  obtain rfl : w = b :=
    c.injOn (h (sub (ball_subset_closedBall hw))).1 (h (hb.trans (by linarith))).1 he
  exact (not_lt_of_ge (dist_comm _ _).le) hw

theorem exists_ed_ball {x} {s : Set S} (hs : s ∈ 𝓝 x) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ y, g.ed y x < ε → y ∈ s := by
  obtain ⟨c,hc,rfl⟩ := Tile.exists_center x
  obtain ⟨m,hm,hg⟩ := exists_between (g.pos c hc)
  have hx := c.open_source.mem_nhds hc
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp <| inter_mem hx
    (inter_mem ((g.smooth c).continuousOn.continuousAt hx (lt_mem_nhds hg))
      (c.continuousAt hc hs))
  refine ⟨ENNReal.ofReal (m * r), by positivity, fun y hy => ?_⟩
  rw [ed_comm] at hy
  have q : y ∈ c '' ball 0 r := by
    by_contra e
    exact hy.not_ge (g.ed_escape c hr (fun _ w => (h w).1) hm.le
      (fun _ w => le_of_lt (h w).2.1) e)
  obtain ⟨z,hz,rfl⟩ := q
  exact (h (ball_subset_closedBall hz)).2.2

theorem tendsto_ed (x : S) : Tendsto (fun y => g.ed y x) (𝓝 x) (𝓝 0) := by
  obtain ⟨c,hc,rfl⟩ := Tile.exists_center x
  rw [← c.map_nhds_eq hc, tendsto_map'_iff]
  obtain ⟨R,hR⟩ := exists_gt (g.stretch c 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => zero_le)
    (h := fun y => ENNReal.ofReal (R * dist y 0))
    ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (g.ed_upper c hc hR))
  simpa using (show Continuous (fun y : ℂ => ENNReal.ofReal (R * dist y 0)) by
    exact ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun y : ℂ => R * dist y 0)).tendsto 0

theorem ed_eq_zero {x y} : g.ed x y = 0 ↔ x = y := by
  refine ⟨fun h => ?_, fun he => he ▸ g.ed_self _⟩
  by_contra e
  obtain ⟨_,hε,hb⟩ := g.exists_ed_ball (x := y) (isOpen_ne_fun continuous_id continuous_const
    |>.mem_nhds (show y ≠ x from Ne.symm e))
  exact hb x (h.trans_lt hε) rfl

/-- Extended metric with the given topology. -/
abbrev eMetricSpace : EMetricSpace S :=
  let e : EMetricSpace S := {
    edist := g.ed
    edist_self := g.ed_self
    edist_comm := g.ed_comm
    edist_triangle := g.ed_triangle
    eq_of_edist_eq_zero := g.ed_eq_zero.mp }
  e.replaceTopology <| TopologicalSpace.ext_nhds fun x =>
    Filter.ext fun s =>
      (show s ∈ 𝓝 x ↔ ∃ ε > 0, {y | g.ed y x < ε} ⊆ s from
        ⟨fun h =>
          let ⟨ε,hε,hs⟩ := g.exists_ed_ball h
          ⟨ε,hε,hs⟩, by
         rintro ⟨ε,hε,hs⟩
         exact mem_of_superset (g.tendsto_ed x (gt_mem_nhds hε)) hs⟩).trans
        (@nhds_basis_eball S x e.toPseudoEMetricSpace).mem_iff.symm

theorem ed_ne_top [PreconnectedSpace S] (x y : S) : g.ed x y ≠ ∞ := by
  let := g.eMetricSpace
  have hu : eball y ∞ = univ :=
    IsClopen.eq_univ ⟨isClosed_eball_top,isOpen_eball⟩ ⟨y, mem_eball_self (by simp)⟩
  apply ne_of_lt
  exact (show x ∈ eball y ∞ by rw [hu]; trivial)

/-- Metric space with distance definitionally `g.d`; compatible
topology definitionally. -/
abbrev metricSpace [PreconnectedSpace S] : MetricSpace S :=
  letI := g.eMetricSpace
  EMetricSpace.toMetricSpace g.ed_ne_top

section bounded

abbrev cutMetric (A : Type*) [e : EMetricSpace A] : EMetricSpace A where
  edist x y := min 1 (edist x y)
  edist_self := by simp
  edist_comm x y := by rw [edist_comm]
  edist_triangle x y z := by
    rw [← min_add_add_right]
    refine le_min ((min_le_left ..).trans le_self_add) ?_
    rw [← min_add_add_left]
    exact le_min ((min_le_left ..).trans le_add_self)
      ((min_le_right ..).trans (edist_triangle ..))
  eq_of_edist_eq_zero := by
    intro x y h
    have : min 1 (edist x y) ≤ 0 := h.le
    simpa [min_le_iff] using this
  toUniformSpace := e.toUniformSpace
  uniformity_edist := by
    rw [PseudoEMetricSpace.uniformity_edist]
    apply le_antisymm
    · refine iInf₂_mono fun _ _ => principal_mono.mpr fun p hp => ?_
      exact lt_of_le_of_lt (min_le_right 1 (edist p.1 p.2)) hp
    · refine le_iInf₂ fun ε h => iInf₂_le_of_le (min 1 ε) (lt_min one_pos h)
        (principal_mono.mpr ?_)
      rintro p (hp : min 1 (edist p.1 p.2) < min 1 ε)
      exact ((min_lt_iff.mp hp).resolve_left (not_lt_of_ge (min_le_left ..))).trans_le
        (min_le_right ..)

/-- Similarly using min 1 ed, also on disconnected surfaces. -/
abbrev boundedMetricSpace : MetricSpace S :=
  letI := g.eMetricSpace
  @EMetricSpace.toMetricSpace _ (cutMetric S)
    (fun _ _ => ne_of_lt ((min_le_left ..).trans_lt ENNReal.one_lt_top))

theorem eventually_boundedMetricSpace (x : S) :
    letI := g.boundedMetricSpace
    ∀ᶠ p in 𝓝 (x,x), dist p.1 p.2 = g.d p.1 p.2 := by
  let := g.eMetricSpace
  change ∀ᶠ p in 𝓝 (x,x), (min 1 (edist p.1 p.2)).toReal = (edist p.1 p.2).toReal
  filter_upwards [(continuous_edist.tendsto (x,x)).eventually
    (gt_mem_nhds (show edist x x < 1 by simp))] with p hp
  rw [min_eq_right hp.le]

end bounded

end ConformalMetric

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

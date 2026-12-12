module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.DiskGeometry

/-!
# Relaxation with slack

Toward *Arithmetic estimates* §C. We solve Dirichlet problems for W disks (any
complete disk target) using pairs of an approximate solution u and
a nonnegative slack r. Think of the pair as a field of balls.
We require local supports: containing balls touching at a given
point, with W center and harmonic radius.

Then against any W tester map v, d(u,v)−r is subharmonic. In
particular a disk replacement of (u,r) by (W extension, harmonic
extension) leaves the new balls within the old ones by maximum
principle. Thus any support at a point on the replacement seam
still works.

Disk replacements are monotone, so these refinements are directed.
If initial slack is zero outside the open set (and at least somewhere
per component), it decays uniformly to zero: otherwise at maximum of
limiting slack one tests via disk replacements centered there and
finds that this plateau is open. We get an actual solution inside
the initial balls.

Uses PeriodRelations `Subharmonic` (MP strategies in particular), `CAT.Disk`,
`DiskReturn.WeakHarmonic`. Compare also PeriodRelations `Disk`'s use of Perron-style
methods within the construction of disks themselves.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open OAI.Analysis.Harmonic
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

variable {s t : Set S} {X : Type*} [MetricSpace X] [WSpace X]

theorem SH.of_support {f : S → ℝ} (hc : ContinuousOn f s)
    (h : ∀ x ∈ interior s, ∃ k ∈ 𝓝 x, ∃ g, SH g k ∧ f x ≤ g x ∧ ∀ y ∈ k, g y ≤ f y) :
    SH f s := by
  intro c
  refine .of_support (hc.comp (c.continuousOn.mono inter_subset_left)
    fun _ hz => hz.2) ?_
  rw [tile_interior]
  rintro z ⟨hz, hx⟩
  obtain ⟨k, hk, g, hg, h₁, h₂⟩ := h _ hx
  exact ⟨_, inter_mem (c.open_source.mem_nhds hz) (c.continuousAt hz hk), _,
    hg c, h₁, fun _ hy => h₂ _ hy.2⟩

theorem WeakHarmonic.uniform_lim {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → S → X} {f : S → X} (h : TendstoUniformlyOn F f l s)
    (hF : ∀ᶠ i in l, WeakHarmonic (F i) s) :
    WeakHarmonic f s := by
  intro c
  exact WHolo.uniform_lim ((h.comp c).mono inter_subset_right)
    (hF.mono fun _ hi => hi c)

/-- Relaxed solution. -/
structure Slack (s : Set S) (X : Type*) [MetricSpace X] [WSpace X] where
  u : C(S, X)
  r : C(S, ℝ)
  nonneg (x : S) : 0 ≤ r x
  support (x : S) (hx : x ∈ s) :
    ∃ k ∈ 𝓝 x, ∃ f a, WeakHarmonic f k ∧ WeakHarmonic a k ∧
      f x = u x ∧ a x = r x ∧
      ∀ y ∈ k, dist (f y) (u y) + r y ≤ a y

namespace Slack

instance : Preorder (Slack s X) where
  le v w := ∀ x, dist (v.u x) (w.u x) + w.r x ≤ v.r x
  le_refl v x := by simp
  le_trans v w z h g x := by
    linear_combination h x + g x + dist_triangle (v.u x) (w.u x) (z.u x)

theorem shrinks {v w : Slack s X} (h : v ≤ w) (x : S) :
    w.r x ≤ v.r x := le_trans (le_add_of_nonneg_left dist_nonneg) (h x)

theorem dist_le {v w : Slack s X} (h : v ≤ w) (x : S) :
    dist (v.u x) (w.u x) ≤ v.r x :=
  le_trans (le_add_of_nonneg_right (w.nonneg x)) (h x)

variable [IsSurface S]

theorem compare (v : Slack s X) {g : S → X} (ht : t ⊆ s) (hg : WeakHarmonic g t) :
    SH (fun x => dist (v.u x) (g x) - v.r x) t := by
  refine .of_support ?_ fun x hx => ?_
  · have := hg.continuousOn; fun_prop
  obtain ⟨k, hk, f, a, hf, ha, e, e', h⟩ := v.support _ (ht (interior_subset hx))
  refine ⟨_, inter_mem hk (mem_interior_iff_mem_nhds.mp hx), _,
    ((hf.mono inter_subset_left).sh_dist (hg.mono inter_subset_right)).sub
      (ha.mono inter_subset_left), by rw [e, e'], fun y hy => ?_⟩
  linear_combination h _ hy.1 + dist_triangle (f y) (v.u y) (g y)

/-! ### Unit tiles in s -/

local notation "D" => closedBall (0 : ℂ) 1

structure Window (s : Set S) extends Tile S where
  ok : D ⊆ toTile.source
  maps : MapsTo toTile D s

namespace Window

variable (c : Window s)

instance : CoeFun (Window s) fun _ => ℂ → S := ⟨fun c => c.toTile⟩

def area : Set S := c '' D

section
omit [IsSurface S]

theorem sub : c.area ⊆ s := image_subset_iff.mpr c.maps

theorem target_area : c.area ⊆ c.target :=
  image_subset_iff.mpr fun _ hz => c.map_source (c.ok hz)

private theorem circle (z : Circle) : (z : ℂ) ∈ D :=
  sphere_subset_closedBall z.prop

theorem interior_area : interior c.area = c '' ball 0 1 := by
  let p : Port S := ⟨c.toTile, 0⟩
  have hp : p.sound := by simpa [Port.sound, Port.radius, p] using c.ok
  simpa [area, Port.disk, Port.radius, Port.core, p] using hp.interior_disk

theorem center : c 0 ∈ interior c.area := by
  rw [c.interior_area]
  exact mem_image_of_mem _ (mem_ball_self one_pos)

end

theorem exists_windows (hs : IsOpen s) {x : S} (hx : x ∈ s) :
    (∃ c : Window s, c 0 = x) ∧
    (∀ᶠ y in 𝓝 x, x = y ∨ ∃ c : Window s, c 0 = x ∧ c 1 = y) := by
  obtain ⟨d, hd, rfl, hs⟩ := Tile.exists_disk (hs.mem_nhds hx) (by norm_num : (0:ℝ)<2)
  have hi : D ⊆ d.source := by rw [hd]; exact closedBall_subset_ball (by norm_num)
  refine ⟨⟨⟨d, hi, fun _ hz => hs (d.map_source (hi hz))⟩, rfl⟩, ?_⟩
  rw [← d.map_nhds_eq (hi (mem_closedBall_self zero_le_one)), eventually_map]
  filter_upwards [closedBall_mem_nhds (0:ℂ) one_pos] with z hz
  obtain rfl | hn := eq_or_ne z 0
  · exact .inl rfl
  have hm : ∀ w ∈ D, z * w + 0 ∈ d.source := fun w hw => hi (by
    simp only [mem_closedBall, dist_zero_right, add_zero, norm_mul] at *
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans hw)
  exact .inr ⟨⟨d.affine z 0 hn, hm, fun w hw => hs (d.map_source (hm _ hw))⟩,
    congrArg d (by ring), congrArg d (by ring)⟩

theorem closed : IsClosed c.area :=
  ((isCompact_closedBall ..).image_of_continuousOn (c.continuousOn.mono c.ok)).isClosed

omit [IsSurface S] in
theorem outside (z : Circle) : c z ∉ interior c.area := by
  rw [c.interior_area]
  rintro ⟨w, hw, he⟩
  rw [c.toTile.injOn (c.ok (ball_subset_closedBall hw)) (c.ok (circle z)) he] at hw
  simp [mem_ball] at hw

theorem mp {f : S → ℝ} (h : SH f c.area)
    (hb : ∀ x ∉ interior c.area, f x ≤ 0) (x : S) :
    f x ≤ 0 := by
  by_cases hx : x ∈ interior c.area
  · obtain ⟨z, hz, rfl⟩ := interior_subset hx
    apply (h.pull_hol (fun _ hw => c.hol (c.ok hw))
      (fun _ hw => mem_image_of_mem _ hw)).le_const_closedBall one_pos _ z hz
    exact fun _ hw => hb _ (c.outside ⟨_, hw⟩)
  exact hb _ hx

omit [IsSurface S] in
theorem edge_cont : Continuous (fun z : Circle => c z) :=
  (c.continuousOn.mono c.ok).comp_continuous continuous_subtype_val circle

variable [DiskSpace X]

theorem replace (u : C(S, X)) :
    ∃ f : C(S, X), WeakHarmonic f c.area ∧ ∀ x ∉ interior c.area, f x = u x := by
  classical
  let v : C(Circle, X) := ⟨fun z => u (c z), u.continuous.comp c.edge_cont⟩
  let f := CAT.fill v ∘ c.symm
  have h : WeakHarmonic f c.area := (weakHarmonic_fill v).comp_hol
    (fun _ hx => c.hol_symm (c.target_area hx)) (by
      rintro _ ⟨z, hz, rfl⟩
      rwa [c.left_inv (c.ok hz)])
  have hb : ∀ x ∈ c.area, x ∉ interior c.area → f x = u x := by
    rw [c.interior_area]
    rintro _ ⟨z, hz, rfl⟩ hn
    rcases disk_cases hz with hi | ⟨z, rfl⟩
    · exact (hn (mem_image_of_mem _ hi)).elim
    unfold f
    rw [Function.comp_apply, c.left_inv (c.ok hz), fill_circle]
    rfl
  refine ⟨⟨c.area.piecewise f u, ?_⟩,
    h.congr (fun _ hx => piecewise_eq_of_mem c.area f u hx), fun x hx => ?_⟩
  · apply continuousOn_univ.mp
    exact ContinuousOn.piecewise
      (fun x hx => hb x (c.closed.frontier_subset hx.2) hx.2.2)
      (by rw [c.closed.closure_eq, univ_inter]; exact h.continuousOn)
      u.continuous.continuousOn
  · simp only [ContinuousMap.coe_mk, piecewise]
    split
    · exact hb _ ‹_› hx
    · rfl

theorem wash_exists (v : Slack s X) :
    ∃ w : Slack s X, v ≤ w ∧ WeakHarmonic w.u c.area ∧ WeakHarmonic w.r c.area ∧
      ∀ x ∉ interior c.area, w.u x = v.u x ∧ w.r x = v.r x := by
  obtain ⟨u, hu, eu⟩ := c.replace v.u
  obtain ⟨r, hr, er⟩ := c.replace v.r
  have nest (x : S) : dist (v.u x) (u x) + r x ≤ v.r x := by
    have := c.mp ((v.compare c.sub hu).add hr.sh) (fun y hy => by
      simp [eu y hy, er y hy]) x
    linarith
  refine ⟨⟨u, r, fun x => ?_, fun x hx => ?_⟩, nest, hu, hr,
    fun x hx => ⟨eu x hx, er x hx⟩⟩
  · exact neg_nonpos.mp (c.mp hr.neg.sh (fun y hy => by rw [er y hy]; have := v.nonneg y; linarith) x)
  · by_cases hi : x ∈ interior c.area
    · exact ⟨_, mem_interior_iff_mem_nhds.mp hi, u, r, hu, hr, rfl, rfl, by simp⟩
    obtain ⟨k, hk, f, a, hf, ha, e, e', h⟩ := v.support x hx
    refine ⟨k, hk, f, a, hf, ha, e.trans (eu x hi).symm, e'.trans (er x hi).symm,
      fun y hy => ?_⟩
    linear_combination nest y + h y hy + dist_triangle (f y) (v.u y) (u y)

def wash (v : Slack s X) : Slack s X :=
  (c.wash_exists v).choose

theorem improves (v : Slack s X) : v ≤ c.wash v :=
  (c.wash_exists v).choose_spec.1

theorem weakHarmonic (v : Slack s X) : WeakHarmonic (c.wash v).u c.area :=
  (c.wash_exists v).choose_spec.2.1

theorem radius (v : Slack s X) : WeakHarmonic (c.wash v).r c.area :=
  (c.wash_exists v).choose_spec.2.2.1

theorem agree (v : Slack s X) (x : S) (hx : x ∉ interior c.area) :
    (c.wash v).u x = v.u x ∧ (c.wash v).r x = v.r x :=
  (c.wash_exists v).choose_spec.2.2.2 x hx

theorem mono {v w : Slack s X} (h : v ≤ w) : c.wash v ≤ c.wash w :=
  fun x => sub_nonpos.mp <| c.mp
    ((((c.weakHarmonic v).sh_dist (c.weakHarmonic w)).add (c.radius w).sh).sub (c.radius v))
    (fun y hy => by
      rw [(c.agree v y hy).1, (c.agree w y hy).1, (c.agree v y hy).2, (c.agree w y hy).2]
      exact sub_nonpos.mpr (h y)) x

theorem shrinkage (v : Slack s X) :
    (c.wash v).r (c 0) ≤ ∫ z : Circle, v.r (c z) ∂OAI.Analysis.Harmonic.circleMeasure := by
  have h := ((c.radius v).sh.pull_hol (fun _ hz => c.hol (c.ok hz))
    (fun _ hz => mem_image_of_mem _ hz)).le_avg one_pos
  simp only [OAI.Analysis.Harmonic.avg_eq_integral_one, Function.comp_apply] at h
  simpa only [(c.agree v _ (c.outside _)).2] using h

end Window

variable [DiskSpace X]

/-- Disk replacements, applying the last-listed disk first. -/
def sweep (v : Slack s X) (l : List (Window s)) : Slack s X :=
  l.foldr (fun c => c.wash) v

theorem sweep_improves (v : Slack s X) (l : List (Window s)) : v ≤ v.sweep l := by
  induction l with
  | nil => exact le_rfl
  | cons c l ih => exact ih.trans (c.improves (v.sweep l))

theorem directed (v : Slack s X) : Directed (· ≤ ·) v.sweep := by
  intro l k
  refine ⟨l ++ k, ?_⟩
  induction l with
  | nil => exact ⟨v.sweep_improves k, le_rfl⟩
  | cons c l ih => exact ⟨c.mono ih.1, ih.2.trans (c.improves _)⟩

variable [CompactSpace S]

-- Plateau propagation: a cap at M costs at least the averaged positive deficit.
private theorem spread (v : Slack s X) {M : ℝ} (c : Window s)
    (cap : ∀ ε > (0:ℝ), ∃ l, ‖(v.sweep l).r‖ < M + ε)
    (floor : ∀ l, M ≤ (v.sweep l).r (c 0)) (l : List (Window s)) :
    M ≤ (v.sweep l).r (c 1) := by
  by_contra! h
  let d := fun z : Circle => max (M - (v.sweep l).r (c z)) 0
  have hd : Continuous d :=
    (continuous_const.sub ((v.sweep l).r.continuous.comp c.edge_cont)).max continuous_const
  have hp : 0 < ∫ z, d z ∂OAI.Analysis.Harmonic.circleMeasure :=
    hd.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1)
      (HasCompactSupport.of_compactSpace _) (fun _ => le_max_right _ _)
      ((sub_pos.mpr h).trans_le (le_max_left _ _)).ne'
  obtain ⟨k, hk⟩ := cap _ hp
  obtain ⟨j, jl, jk⟩ := v.directed l k
  have hc := (floor (c :: j)).trans (c.shrinkage (v.sweep j))
  let B := max ‖(v.sweep k).r‖ M
  have he := loop_integrable ((v.sweep j).r.continuous.comp c.edge_cont)
  have : M + ∫ z, d z ∂OAI.Analysis.Harmonic.circleMeasure ≤ B := calc
    _ ≤ (∫ z : Circle, (v.sweep j).r (c z) ∂OAI.Analysis.Harmonic.circleMeasure) + ∫ z, d z ∂OAI.Analysis.Harmonic.circleMeasure :=
      add_le_add_left hc _
    _ = ∫ z : Circle, (v.sweep j).r (c z) + d z ∂OAI.Analysis.Harmonic.circleMeasure :=
      (integral_add he (loop_integrable hd)).symm
    _ ≤ ∫ _ : Circle, B ∂OAI.Analysis.Harmonic.circleMeasure := by
      refine integral_mono (he.add (loop_integrable hd)) (integrable_const _) ?_
      intro z
      change (v.sweep j).r (c z) + d z ≤ B
      rw [← le_sub_iff_add_le']
      exact max_le
        (sub_le_sub (le_max_right ..) (shrinks jl _))
        (sub_nonneg.mpr ((shrinks jk _).trans ((ContinuousMap.apply_le_norm ..).trans (le_max_left ..))))
    _ = B := by simp
  exact (max_lt hk (lt_add_of_pos_right M hp)).not_ge this

theorem decays (v : Slack s X) (hs : IsOpen s)
    (hb : ∀ x ∉ s, v.r x = 0)
    (h0 : ∀ x, ∃ y ∈ connectedComponent x, v.r y = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ l, ‖(v.sweep l).r‖ < ε := by
  by_contra! hn
  let M := ⨅ l, ‖(v.sweep l).r‖
  have hp : 0 < M := hε.trans_le (le_ciInf hn)
  have hm (l) : M ≤ ‖(v.sweep l).r‖ := by
    exact ciInf_le ⟨ε, by rintro _ ⟨i,rfl⟩; exact hn i⟩ l
  let K := fun l => {x | M ≤ (v.sweep l).r x}
  have hk (l) : IsClosed (K l) := isClosed_le continuous_const (v.sweep l).r.continuous
  have hn (l) : (K l).Nonempty := by
    by_contra he
    exact (hm l).not_gt (((v.sweep l).r.norm_lt_iff hp).mpr fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg ((v.sweep l).nonneg _)]
      exact lt_of_not_ge fun h => he ⟨x, h⟩)
  have hd : Directed (· ⊇ ·) K := by
    intro i j
    obtain ⟨l, hi, hj⟩ := v.directed i j
    exact ⟨l, fun _ hx => le_trans hx (shrinks hi _), fun _ hx => le_trans hx (shrinks hj _)⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K hd hn (fun l => (hk l).isCompact) hk
  have high {y : S} (hy : y ∈ ⋂ l, K l) : v.r y ≠ 0 := by
    have : M ≤ v.r y := mem_iInter.mp hy []
    exact (hp.trans_le this).ne'
  have cl : IsClopen (⋂ l, K l) := by
    refine ⟨isClosed_iInter hk, isOpen_iff_mem_nhds.mpr fun y hy => ?_⟩
    have hys : y ∈ s := not_not.mp fun h => high hy (hb y h)
    filter_upwards [(Window.exists_windows hs hys).2] with z hz
    rcases hz with rfl | ⟨c, rfl, rfl⟩
    · exact hy
    exact mem_iInter.mpr (v.spread c
      (fun ε h => exists_lt_of_ciInf_lt (lt_add_of_pos_right M h)) (mem_iInter.mp hy))
  obtain ⟨y, hy, he⟩ := h0 x
  exact high (cl.connectedComponent_subset hx hy) he

/-- Intersection solution. -/
theorem solve [CompleteSpace X] (v : Slack s X) (hs : IsOpen s)
    (hb : ∀ x ∉ s, v.r x = 0)
    (h0 : ∀ x, ∃ y ∈ connectedComponent x, v.r y = 0) :
    ∃ f : C(S, X), WeakHarmonic f s ∧ ∀ x, dist (v.u x) (f x) ≤ v.r x := by
  let ι := range v.sweep
  let f := fun i : ι => i.val.u
  have : IsDirectedOrder ι := by
    constructor
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    obtain ⟨k, h₁, h₂⟩ := v.directed i j
    exact ⟨⟨_, k, rfl⟩, h₁, h₂⟩
  have h : CauchySeq f := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨l, hl⟩ := v.decays hs hb h0 _ (half_pos hε)
    let i : ι := ⟨_, l, rfl⟩
    refine ⟨ball (f i) (ε/2), ?_, fun _ hx _ hy => (dist_triangle_right ..).trans_lt
      ((add_lt_add (mem_ball.mp hx) (mem_ball.mp hy)).trans_eq (add_halves ε))⟩
    rw [mem_map]
    filter_upwards [eventually_ge_atTop i] with j hj
    rw [mem_preimage, mem_ball, dist_comm, ContinuousMap.dist_lt_iff (half_pos hε)]
    exact fun x => (dist_le hj x).trans_lt ((ContinuousMap.apply_le_norm ..).trans_lt hl)
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete h
  refine ⟨u, WeakHarmonic.of_locally u.continuous.continuousOn (fun x hx => ?_), fun x => ?_⟩
  · obtain ⟨c, rfl⟩ := (Window.exists_windows hs (interior_subset hx)).1
    let g : ι → ι := fun i => ⟨c.wash i.val, by
      rcases i with ⟨_, l, rfl⟩
      exact ⟨c :: l, rfl⟩⟩
    have hg : Tendsto g atTop atTop :=
      tendsto_atTop_mono (f := id) (fun _ => c.improves _) tendsto_id
    exact ⟨_, mem_interior_iff_mem_nhds.mp c.center,
      WeakHarmonic.uniform_lim
        ((ContinuousMap.tendsto_iff_tendstoUniformly.mp (hu.comp hg)).tendstoUniformlyOn)
        (.of_forall fun i => c.weakHarmonic i.val)⟩
  · exact le_of_tendsto' (tendsto_const_nhds.dist
      ((ContinuousMap.tendsto_iff_tendstoUniformly.mp hu).tendsto_at x)) (by
        rintro ⟨_, l, rfl⟩
        exact dist_le (v.sweep_improves l) x)

end Slack

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

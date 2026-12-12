module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.RelaxedBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.FlatInterpolation

/-!
# Putting in at ports

*Arithmetic estimates* §C. Existence by a raft (initial slack): interpolate on
collars with depth-linear centers and slack, constant elsewhere.
Even at the outer seam we have support by the constant slack ball.
Thus `Slack.solve` applies.

Includes gluing, transport, and restriction to closed W subspaces.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

variable {ι κ : Type} {P : ι → Port S}

/-- Paste across holes in a sea. -/
theorem Legal.paste [T2Space S] [Finite ι] (h : Legal P)
    {Z : Type*} [TopologicalSpace Z] {f : ι → S → Z} {g : S → Z}
    (hf : ∀ i, ContinuousOn (f i) (P i).disk) (hg : ContinuousOn g (sea P))
    (he : ∀ i z, f i ((P i).read 0 z) = g ((P i).read 0 z)) :
    ∃ v : S → Z, Continuous v ∧ EqOn v g (sea P) ∧ ∀ i, EqOn v (f i) (P i).disk := by
  have aux (x : S) : ∃ y, (x ∈ sea P → y = g x) ∧ ∀ i, x ∈ (P i).disk → y = f i x := by
    by_cases hx : ∃ i, x ∈ (P i).disk
    · obtain ⟨i, hi⟩ := hx
      refine ⟨f i x, fun hs => ?_, fun j hj => ?_⟩
      · obtain ⟨z, rfl⟩ := ((h.sound i).rim ▸
          (show x ∈ (P i).disk \ (P i).core from ⟨hi, mem_sea.mp hs i⟩) :
          x ∈ range ((P i).read 0))
        exact he i z
      · obtain rfl | hne := eq_or_ne i j
        · rfl
        exact (disjoint_left.mp (h.disjoint hne) hi hj).elim
    exact ⟨g x, fun _ => rfl, fun i hi => (hx ⟨i,hi⟩).elim⟩
  choose v hv hv' using aux
  refine ⟨v, ?_, hv, fun i x => hv' x i⟩
  have hc (i) := (h.sound i).closed
  have hf' : ContinuousOn v (⋃ i, (P i).disk) :=
    (locallyFinite_of_finite _).continuousOn_iUnion hc
      (fun i => (hf i).congr (fun x => hv' x i))
  exact continuousOn_univ.mp ((hf'.union_of_isClosed (hg.congr hv)
    (isClosed_iUnion_of_finite hc) h.isClosed_sea).mono fun x _ =>
      or_iff_not_imp_left.mpr (fun hx => ocean_subset_sea hx))

theorem Legal.fill_sea [T2Space S] [Finite ι] (h : Legal P)
    {X : Type*} [MetricSpace X] [WSpace X] {a : ι → X} {u : S → X}
    (hc : ContinuousOn u (sea P)) (hu : WeakHarmonic u (ocean P))
    (hb : ∀ i z, u ((P i).read 0 z) = a i) :
    ∃ v, Filled P a v ∧ EqOn v u (sea P) := by
  obtain ⟨v, c, hv, he⟩ := h.paste (f := fun i _ => a i)
    (fun _ => continuousOn_const) hc
    (fun i z => (hb i z).symm)
  exact ⟨v, ⟨c, he, hu.congr (hv.mono ocean_subset_sea)⟩, hv⟩

section

variable {p : Port S} {w : ℝ}

theorem Port.sound.weakHarmonic_depth (hp : (p.add w).sound) :
    WeakHarmonic p.depth ((p.add w).disk \ p.core) := by
  have ht := (sdiff_subset (t := p.core)).trans hp.disk_target
  change _ ⊆ p.tile.target at ht
  refine ((weakHarmonic_log (s := {0}ᶜ) (fun _ h => h)).comp_hol
    (fun _ hx => p.tile.hol_symm (ht hx)) ?_).sub (WeakHarmonic.const _)
  intro x hx (he : p.tile.symm x = 0)
  apply hx.2
  rw [← p.tile.right_inv (ht hx), he]
  exact p.center_mem_core

theorem Port.sound.maps_depth (hp : (p.add w).sound) (hw : 0 ≤ w) :
    MapsTo p.depth ((p.add w).disk \ p.core) (Icc 0 w) := by
  rintro x ⟨ho, hi⟩
  obtain ⟨t, ht, z, rfl⟩ := hp.exists_read hw ho hi
  rwa [(p.sound_mono hp ht.2).depth_read z]

variable [IsSurface S]

private theorem fraction (hp : (p.add w).sound) (hw : 0 < w) :
    ∃ f : S → ℝ, ContinuousOn f (p.add w).disk ∧ MapsTo f (p.add w).disk I ∧
      WeakHarmonic f ((p.add w).disk \ p.core) ∧
      EqOn f (fun _ => 0) p.disk ∧ ∀ z, f (p.read w z) = 1 := by
  classical
  let f := fun x => if x ∈ p.core then 0 else w⁻¹ * p.depth x
  have h0 : EqOn f (fun _ => 0) p.disk := by
    intro x hx
    unfold f
    split
    · rfl
    rename_i hn
    have hx' : x ∈ p.disk \ p.core := ⟨hx, hn⟩
    rw [(hp.base hw.le).rim] at hx'
    obtain ⟨z, rfl⟩ := hx'
    rw [(p.sound_mono hp hw.le).depth_read, mul_zero]
  have h : WeakHarmonic f ((p.add w).disk \ p.core) :=
    (hp.weakHarmonic_depth.mul w⁻¹).congr fun _ hx => ite_eq_right hx.2
  refine ⟨f, ?_, ?_, h, h0, ?_⟩
  · exact (h.continuousOn.union_of_isClosed (continuousOn_const.congr h0)
      (hp.closed.sdiff (hp.base hw.le).core_open) (hp.base hw.le).closed).mono
      (fun _ hx => or_iff_not_imp_right.mpr
        fun hn => ⟨hx, fun hi => hn (p.core_subset_disk hi)⟩)
  · intro x hx
    unfold f
    split
    · exact left_mem_Icc.mpr zero_le_one
    rename_i hn
    obtain ⟨h₁, h₂⟩ := hp.maps_depth hw.le ⟨hx, hn⟩
    rw [← div_eq_inv_mul]
    exact ⟨div_nonneg h₁ hw.le, (div_le_one hw).mpr h₂⟩
  · intro z
    rw [show f _ = _ from ite_eq_right (hp.read_not_core hw.le z), hp.depth_read,
      inv_mul_cancel₀ hw.ne']

end

variable [IsSurface S] [Finite ι]
  {X : Type*} [MetricSpace X] [WSpace X]

section

variable [Space X]

private theorem raft (hp : Legal P) (a : ι → X) (b : X) :
    ∃ v : Slack (ocean P) X,
      (∀ i, ∀ x ∈ (P i).disk, v.u x = a i ∧ v.r x = 0) ∧
      (∀ x ∉ bay P, v.u x = b ∧ v.r x = 0) := by
  classical
  obtain ⟨w, hw, h⟩ := hp.buffer
  let q := puff P w
  have hay (i) : (q i).disk ⊆ bay P := h.disk_bay i
  have ho (x) (hx : x ∉ bay P) : x ∈ sea q :=
    mem_sea.mpr fun i hi => hx (hay i ((q i).core_subset_disk hi))
  choose t ct ht lt et bt using fun i => fraction (p := P i) (h.sound i) hw
  obtain ⟨M', hm⟩ := (finite_range fun i => dist (a i) b).bddAbove
  let M := max M' 0
  have hM : 0 ≤ M := le_max_right ..
  let f (i : ι) (x : S) := (chord (a i) b (step (t i x)), M * t i x)
  let r := (bay P).piecewise (fun _ => M) (fun _ => 0)
  have lr : IsLocallyConstant r := by
    refine (IsLocallyConstant.iff_exists_open _).mpr ?_
    intro x
    by_cases hx : x ∈ bay P
    · exact ⟨_, (bay_clopen P).2, hx, fun _ hy => by simp [r, hx, hy]⟩
    · exact ⟨_, (bay_clopen P).1.isOpen_compl, hx, fun _ hy => by
        simp [r, hx, show _ ∉ bay P from hy]⟩
  have cr := lr.continuous
  have cf (i) : ContinuousOn (f i) (q i).disk := by
    have hi : ContinuousOn (t i) (q i).disk := ct i
    unfold f
    fun_prop
  obtain ⟨v, c, e, d⟩ := h.paste cf
    ((continuous_const (y := b)).prodMk cr).continuousOn (fun i z => by
      rw [puff_apply, Port.read_add, add_zero]
      have hi := hay i ((P i).read_mem w z)
      simp [f, bt, r, hi])
  have facts (x) : 0 ≤ (v x).2 ∧ dist b (v x).1 + (v x).2 ≤ r x := by
    by_cases hx : x ∈ sea q
    · rw [e hx]
      unfold r
      by_cases h : x ∈ bay P <;> simp [h, hM]
    obtain ⟨i, hi⟩ := not_forall_not.mp (mt mem_sea.mpr hx)
    have hi := (q i).core_subset_disk hi
    have t' := ht i hi
    rw [d i hi, show r x = M by simp [r, hay i hi]]
    simp only [f]
    rw [dist_comm, dist_chord_right, coe_step t']
    refine ⟨mul_nonneg hM t'.1, ?_⟩
    have h0 := sub_nonneg.mpr t'.2
    have h1 : dist (a i) b ≤ M := (hm (mem_range_self i)).trans (le_max_left ..)
    linear_combination (1 - t i x) * h1
  refine ⟨⟨⟨_, c.fst⟩, ⟨_, c.snd⟩, fun x => (facts x).1, ?_⟩, ?_, ?_⟩
  · intro x hx
    simp only [ContinuousMap.coe_mk]
    by_cases hxq : x ∈ sea q
    · exact ⟨_, lr.eventually_eq x, _, _, .const b, .const (r x),
        by rw [e hxq], by rw [e hxq],
        fun y hy => (facts y).2.trans_eq hy⟩
    obtain ⟨i, hi⟩ := not_forall_not.mp (mt mem_sea.mpr hxq)
    have hk : (q i).disk \ (P i).core ∈ 𝓝 x :=
      mem_of_superset (inter_mem ((h.sound i).core_open.mem_nhds hi)
        (hp.isOpen_ocean.mem_nhds hx))
        fun _ hy => ⟨(q i).core_subset_disk hy.1,
          mem_sea.mp (ocean_subset_sea hy.2) i⟩
    refine ⟨_, hk, fun y => (f i y).1, fun y => (f i y).2,
      (lt i).chord _ _ (fun _ hy => ht i hy.1), (lt i).mul M, ?_, ?_, fun y hy => ?_⟩
    · rw [d i ((q i).core_subset_disk hi)]
    · rw [d i ((q i).core_subset_disk hi)]
    · simp [d i hy.1]
  · intro i x hx
    change (v x).1 = _ ∧ (v x).2 = _
    rw [d i ((P i).disk_subset_add hw.le hx)]
    simp [f, et i hx]
  · intro x hx
    change (v x).1 = _ ∧ (v x).2 = _
    rw [e (ho x hx)]
    simp [r, hx]

variable [DiskSpace X] [CompleteSpace X] [CompactSpace S]

theorem Legal.filled_off (h : Legal P) (a : ι → X) (b : X) :
    ∃ f, Filled P a f ∧ ∀ x ∉ bay P, f x = b := by
  obtain ⟨v, d, e⟩ := raft h a b
  have hb (x : S) (hx : x ∉ ocean P) : v.r x = 0 := by
    obtain ⟨i, hi⟩ := not_forall_not.mp (mt mem_ocean.mpr hx)
    exact (d i x hi).2
  have h0 (x : S) : ∃ y ∈ connectedComponent x, v.r y = 0 := by
    by_cases hx : x ∈ bay P
    · obtain ⟨i, hi⟩ := hx
      exact ⟨_, hi, (d i _ (P i).center_mem_disk).2⟩
    exact ⟨x, mem_connectedComponent, (e x hx).2⟩
  obtain ⟨f, hf, hv⟩ := v.solve h.isOpen_ocean hb h0
  have g (x : S) (z : X) (hz : v.u x = z ∧ v.r x = 0) : f x = z :=
    (dist_le_zero.mp ((hv x).trans_eq hz.2)).symm.trans hz.1
  exact ⟨_, ⟨f.continuous, fun i x hx => g _ _ (d i x hx), hf⟩,
    fun x hx => g _ _ (e x hx)⟩

theorem Legal.ball (h : Legal P) {a : ι → X} {b : X} {M : ℝ}
    (hM : 0 ≤ M) (ha : ∀ i, dist (a i) b ≤ M) :
    ∃ f, Filled P a f ∧ ∀ x, dist (f x) b ≤ M := by
  obtain ⟨f, hf, e⟩ := h.filled_off a b
  refine ⟨_, hf, fun x => ?_⟩
  by_cases hx : x ∈ bay P
  · exact hf.max h ha x hx
  simpa [e x hx]

theorem Legal.filled [Nonempty X] (h : Legal P) (a : ι → X) :
    Filled P a (SurfaceEnergy.fill P a) :=
  Classical.epsilon_spec ((h.filled_off a (Classical.ofNonempty)).imp fun _ p => p.1)

theorem Filled.mem {a : ι → X} {f : S → X} (hf : Filled P a f) (hp : Legal P)
    {s : Set X} (hc : IsClosed s) (hv : Geoconvex s) (hw : WClosed s)
    (ha : ∀ i, a i ∈ s) :
    MapsTo f (bay P) s := by
  intro x hx
  let d (i : ι) : s := ⟨a i, ha i⟩
  have : Nonempty s := by obtain ⟨i, -⟩ := hx; exact ⟨d i⟩
  have := hc.completeSpace_coe
  have := hv.space
  let := hw.space
  have := hw.disk
  rw [hf.unique hp ((hp.filled d).map hw.wMap_val) hx]
  exact (SurfaceEnergy.fill P d x).property

end

variable {Y : Type*} [MetricSpace Y] [WSpace Y] [DiskSpace Y]

omit [Finite ι] [IsSurface S] in
theorem Filled.twist {a : ι → X} {f : S → X} (hf : Filled P a f) (hp : Legal P)
    {g : S → X → Y} (hl : IsLocallyConstant g) (hw : ∀ x, WMap (g x)) :
    Filled P (fun i => g (P i).center (a i)) (fun x => g x (f x)) := by
  have c : Continuous (fun x => g x (f x)) := continuous_iff_continuousAt.mpr fun x =>
    ((hw x).continuous.comp hf.continuous).continuousAt.congr
      ((hl.eventually_eq x).mono fun _ h => congrFun h.symm _)
  refine ⟨c, ?_, WeakHarmonic.of_locally c.continuousOn (fun x hx => ?_)⟩
  · intro i x hx
    dsimp only
    rw [hl.apply_eq_of_isPreconnected (hp.sound i).preconnected hx (P i).center_mem_disk,
      hf.eq i hx]
  · exact ⟨_, inter_mem (mem_interior_iff_mem_nhds.mp hx) (hl.eventually_eq x),
      (((hf.weakHarmonic.map (hw x)).mono inter_subset_left).congr fun _ hy => congrFun hy.2 _)⟩

theorem Filled.natural [CompactSpace S] [IsSurface T] {Q : κ → Port T}
    {a : ι → X} {b : κ → Y} {f : S → X} {g : T → Y}
    (hf : Filled P a f) (hP : Legal P) (hg : Filled Q b g)
    {p : S → T} (hp : Hol p) (h : MapsTo p (ocean P) (ocean Q))
    {α : X → Y} (hα : WMap α)
    (hm : ∀ i, ∃ j, MapsTo p (P i).disk (Q j).disk ∧ α (a i) = b j) :
    EqOn (α ∘ f) (g ∘ p) (bay P) := by
  refine (hf.map hα).unique hP
    ⟨hg.continuous.comp (continuous_iff_continuousAt.mpr fun x => (hp x).continuousAt),
      fun i x hx => ?_, hg.weakHarmonic.comp_hol (fun x _ => hp x) h⟩
  obtain ⟨j, hj, e⟩ := hm i
  exact (hg.eq j (hj hx)).trans e.symm

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

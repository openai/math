module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.SurfaceCalculus

/-!
# Geometry of ports

API for Surface disks and the `Legal` condition. Also apply
the `WeakHarmonic` / `SH` calculus to comparison of fillings. *Arithmetic estimates* §C.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

namespace Port
variable (p : Port S) {s t : ℝ}

@[simp] theorem tile_add (s : ℝ) : (p.add s).tile = p.tile := rfl
@[simp] theorem level_add (s : ℝ) : (p.add s).level = p.level + s := rfl
@[simp] theorem center_add (s : ℝ) : (p.add s).center = p.center := rfl
@[simp] theorem add_zero : p.add 0 = p := by cases p; simp [add]
theorem add_add (s t : ℝ) : (p.add s).add t = p.add (s + t) := by
  simp [add, add_assoc]

theorem radius_pos : 0 < p.radius := Real.exp_pos _
theorem radius_add (s : ℝ) : (p.add s).radius = p.radius * Real.exp s :=
  Real.exp_add ..

theorem radius_strictMono : StrictMono (fun s => (p.add s).radius) :=
  fun _ _ h => Real.exp_lt_exp.mpr (add_lt_add_right h _)

theorem radius_mono (h : s ≤ t) : (p.add s).radius ≤ (p.add t).radius :=
  p.radius_strictMono.monotone h

theorem core_subset_disk : p.core ⊆ p.disk := image_mono ball_subset_closedBall
theorem core_mono (h : s ≤ t) : (p.add s).core ⊆ (p.add t).core :=
  image_mono (ball_subset_ball (p.radius_mono h))

theorem disk_mono (h : s ≤ t) : (p.add s).disk ⊆ (p.add t).disk :=
  image_mono (closedBall_subset_closedBall (p.radius_mono h))

theorem disk_subset_core (h : s < t) : (p.add s).disk ⊆ (p.add t).core :=
  image_mono (closedBall_subset_ball (p.radius_strictMono h))

theorem disk_add_subset (h : s ≤ 0) : (p.add s).disk ⊆ p.disk := by
  simpa using p.disk_mono h

theorem disk_subset_add (h : 0 ≤ s) : p.disk ⊆ (p.add s).disk := by
  simpa using p.disk_mono h

theorem disk_subset_core_add (h : 0 < s) : p.disk ⊆ (p.add s).core := by
  simpa using p.disk_subset_core h

theorem center_mem_core : p.center ∈ p.core := ⟨_, mem_ball_self p.radius_pos, rfl⟩

theorem center_mem_disk : p.center ∈ p.disk := p.core_subset_disk p.center_mem_core

def offset (s : ℝ) (z : Circle) : ℂ := (p.add s).radius * (z : ℂ)

@[simp] theorem norm_offset (s : ℝ) (z : Circle) : ‖p.offset s z‖ = (p.add s).radius := by
  simp [offset, abs_of_pos (p.add s).radius_pos]

theorem read_eq (s : ℝ) (z : Circle) : p.read s z = p.tile (p.offset s z) := rfl

theorem read_add (s t : ℝ) (z : Circle) : (p.add s).read t z = p.read (s + t) z := by
  rw [read, add_add]; rfl

theorem read_mem (s : ℝ) (z : Circle) : p.read s z ∈ (p.add s).disk :=
  ⟨p.offset s z, by simp [mem_closedBall], rfl⟩

theorem read_zero_mem (z : Circle) : p.read 0 z ∈ p.disk := by
  simpa using p.read_mem 0 z

theorem read_core (h : s < t) (z : Circle) : p.read s z ∈ (p.add t).core :=
  p.disk_subset_core h (p.read_mem ..)

theorem read_disk (h : s ≤ t) (z : Circle) : p.read s z ∈ (p.add t).disk :=
  p.disk_mono h (p.read_mem ..)

theorem exists_offset {w : ℂ} (h : ‖w‖ = (p.add s).radius) : ∃ z, p.offset s z = w := by
  refine ⟨⟨w / (p.add s).radius, ?_⟩, mul_div_cancel₀ w ?_⟩
  · change _ ∈ sphere (0 : ℂ) 1
    simp [h, abs_of_pos (p.add s).radius_pos, (p.add s).radius_pos.ne']
  · exact_mod_cast (p.add s).radius_pos.ne'

@[fun_prop] theorem continuous_offset :
    Continuous (fun q : ℝ × Circle => p.offset q.1 q.2) := by
  simp only [offset, radius_add]; fun_prop

def depth (x : S) : ℝ := Real.log ‖p.tile.symm x‖ - p.level

theorem depth_add (s : ℝ) (x : S) : (p.add s).depth x = p.depth x - s := by
  simp only [depth, tile_add, level_add]; ring

theorem depth_tile {w : ℂ} (hw : w ∈ p.tile.source) :
    p.depth (p.tile w) = Real.log ‖w‖ - p.level := by
  rw [depth, p.tile.left_inv hw]

theorem sound_mono (ht : (p.add t).sound) (h : s ≤ t) : (p.add s).sound :=
  (closedBall_subset_closedBall (p.radius_mono h)).trans ht

variable {p}

namespace sound

theorem down (hp : p.sound) (h : s ≤ 0) : (p.add s).sound :=
  p.sound_mono (by simpa) h

theorem base (hp : (p.add s).sound) (h : 0 ≤ s) : p.sound := by
  simpa using p.sound_mono hp h

variable (hp : p.sound)
include hp

theorem zero : (0 : ℂ) ∈ p.tile.source := hp (mem_closedBall_self p.radius_pos.le)

theorem disk_target : p.disk ⊆ p.tile.target :=
  image_subset_iff.mpr fun _ hw => p.tile.map_source (hp hw)

theorem mem_disk {w : ℂ} (hw : w ∈ p.tile.source) :
    p.tile w ∈ p.disk ↔ ‖w‖ ≤ p.radius := by
  rw [← dist_zero_right w, ← mem_closedBall]
  constructor
  · rintro ⟨w', hw', he⟩
    rwa [← p.tile.injOn (hp hw') hw he]
  · exact mem_image_of_mem _

theorem mem_core {w : ℂ} (hw : w ∈ p.tile.source) :
    p.tile w ∈ p.core ↔ ‖w‖ < p.radius := by
  rw [← dist_zero_right w, ← mem_ball]
  constructor
  · rintro ⟨w', hw', he⟩
    rwa [← p.tile.injOn (hp (ball_subset_closedBall hw')) hw he]
  · exact mem_image_of_mem _

theorem core_open : IsOpen p.core :=
  p.tile.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hp)

theorem compact : IsCompact p.disk :=
  (isCompact_closedBall ..).image_of_continuousOn (p.tile.continuousOn.mono hp)

theorem closed [T2Space S] : IsClosed p.disk := hp.compact.isClosed

theorem preconnected : IsPreconnected p.disk :=
  (convex_closedBall ..).isPreconnected.image _ (p.tile.continuousOn.mono hp)

theorem component : p.disk ⊆ connectedComponent p.center :=
  hp.preconnected.subset_connectedComponent p.center_mem_disk

theorem closure_core [T2Space S] : closure p.core = p.disk := by
  refine Subset.antisymm (closure_minimal p.core_subset_disk hp.closed) ?_
  rw [disk, ← closure_ball _ p.radius_pos.ne']
  exact ContinuousOn.image_closure (p.tile.continuousOn.mono
    (by rw [closure_ball _ p.radius_pos.ne']; exact hp))

theorem interior_disk : interior p.disk = p.core := by
  refine Subset.antisymm ?_ (interior_maximal p.core_subset_disk hp.core_open)
  intro x hx
  obtain ⟨w, hw, rfl⟩ := interior_subset hx
  refine ⟨w, ?_, rfl⟩
  rw [← interior_closedBall _ p.radius_pos.ne', mem_interior_iff_mem_nhds]
  filter_upwards [p.tile.open_source.mem_nhds (hp hw),
    p.tile.continuousAt (hp hw) (mem_interior_iff_mem_nhds.mp hx)] with z hz hz'
  simpa [mem_closedBall] using (hp.mem_disk hz).mp hz'

theorem rim : p.disk \ p.core = range (p.read 0) := by
  ext x
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hn⟩
    obtain ⟨z, rfl⟩ := p.exists_offset (s := 0) (w := w) (by
      rw [p.add_zero]
      exact (by simpa [mem_closedBall] using hw : ‖w‖ ≤ p.radius).antisymm
        (le_of_not_gt fun h => hn ((hp.mem_core (hp hw)).mpr h)))
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    refine ⟨p.read_zero_mem _, ?_⟩
    rw [read_eq, hp.mem_core (hp (by simp [mem_closedBall]))]
    simp

theorem frontier_disk [T2Space S] : frontier p.disk = range (p.read 0) := by
  rw [hp.closed.frontier_eq, hp.interior_disk, hp.rim]

omit hp

theorem offset_source (h : (p.add s).sound) (z : Circle) : p.offset s z ∈ p.tile.source :=
  h (by simp [mem_closedBall])

theorem depth_read (h : (p.add s).sound) (z : Circle) : p.depth (p.read s z) = s := by
  rw [read_eq, depth_tile _ (h.offset_source z), norm_offset, radius, Real.log_exp, level_add]
  ring

theorem continuousAt_read (h : (p.add s).sound) (z : Circle) :
    ContinuousAt (Function.uncurry p.read) (s, z) :=
  ContinuousAt.comp (f := Function.uncurry p.offset)
    (p.tile.continuousAt (h.offset_source z)) p.continuous_offset.continuousAt

theorem continuous_read (h : (p.add s).sound) : Continuous (p.read s) :=
  continuous_iff_continuousAt.mpr fun z => (h.continuousAt_read z).comp
    (f := fun w => (s, w)) (by fun_prop)

theorem read_not_disk (h : (p.add s).sound) (hs : 0 < s) (z : Circle) :
    p.read s z ∉ p.disk := by
  rw [read_eq, (h.base hs.le).mem_disk (h.offset_source _), norm_offset]
  simpa using (p.radius_strictMono hs).not_ge

theorem read_not_core (h : (p.add s).sound) (hs : 0 ≤ s) (z : Circle) :
    p.read s z ∉ p.core := by
  rw [read_eq, (h.base hs).mem_core (h.offset_source _), norm_offset]
  simpa using (p.radius_mono hs).not_gt

theorem exists_read (h : (p.add s).sound) (hs : 0 ≤ s) {x : S}
    (ho : x ∈ (p.add s).disk) (hi : x ∉ p.core) :
    ∃ t ∈ Icc (0 : ℝ) s, ∃ z, p.read t z = x := by
  obtain ⟨w, hw, rfl⟩ := ho
  have hl : p.radius ≤ ‖w‖ :=
    le_of_not_gt fun ha => hi (((h.base hs).mem_core (h hw)).mpr ha)
  have hpw := p.radius_pos.trans_le hl
  let t := Real.log ‖w‖ - p.level
  have he : ‖w‖ = (p.add t).radius := by
    rw [radius, level_add, add_sub_cancel _ _, Real.exp_log hpw]
  rw [mem_closedBall, dist_zero_right, he] at hw
  refine ⟨t, ⟨p.radius_strictMono.le_iff_le.mp (by simpa [← he]),
    p.radius_strictMono.le_iff_le.mp hw⟩, ?_⟩
  obtain ⟨z, hz⟩ := p.exists_offset he
  exact ⟨z, congrArg p.tile hz⟩

include hp

theorem buffer {U : Set S} (ho : IsOpen U) (hs : p.disk ⊆ U) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (p.add t).sound ∧ (p.add t).disk ⊆ U := by
  obtain ⟨δ, hδ, hd⟩ := (isCompact_closedBall ..).exists_cthickening_subset_open
    (p.tile.isOpen_inter_preimage ho) (subset_inter hp (image_subset_iff.mp hs))
  rw [cthickening_closedBall hδ.le p.radius_pos.le] at hd
  have c : Continuous (fun t => (p.add t).radius) := by simp_rw [radius_add]; fun_prop
  filter_upwards [(c.tendsto 0).eventually (gt_mem_nhds (a := δ + p.radius) (by simpa))]
    with t ht
  have e := (closedBall_subset_closedBall ht.le).trans hd
  exact ⟨e.trans inter_subset_left, image_subset_iff.mpr (e.trans inter_subset_right)⟩

theorem buffer_sound : ∀ᶠ t in 𝓝 (0 : ℝ), (p.add t).sound := by
  simpa using hp.buffer isOpen_univ (subset_univ _)

theorem buffer_disjoint [T2Space S] {q : Port S} (hq : q.sound) (h : Disjoint p.disk q.disk) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Disjoint (p.add t).disk (q.add t).disk := by
  obtain ⟨U, V, u, v, hu, hv, hd⟩ := SeparatedNhds.of_isCompact_isCompact hp.compact hq.compact h
  filter_upwards [hp.buffer u hu, hq.buffer v hv] with t ht ht'
  exact hd.mono ht.2 ht'.2

end sound
end Port

variable {ι κ : Type} {P : ι → Port S} {r s : ι → ℝ} {w t : ℝ} {i : ι}

theorem Legal.comp {k : κ → ι} (hP : Legal P) (hk : Function.Injective k) :
    Legal (P ∘ k) :=
  ⟨fun i => hP.sound (k i), fun _ _ h => hP.disjoint (hk.ne h)⟩

theorem puff_apply : puff P w i = (P i).add w := rfl
theorem widen_apply : widen P r i = (P i).add (r i) := rfl

@[simp] theorem widen_zero (P : ι → Port S) : widen P 0 = P := by
  funext i; simp [widen]

theorem widen_widen (P : ι → Port S) (r s : ι → ℝ) :
    widen (widen P r) s = widen P (r + s) := by
  funext i; simp [widen, Port.add_add]

@[simp] theorem puff_zero (P : ι → Port S) : puff P 0 = P := widen_zero P
theorem puff_puff (P : ι → Port S) (w t : ℝ) : puff (puff P w) t = puff P (w + t) :=
  widen_widen P (fun _ => w) (fun _ => t)

theorem Legal.widen_mono (h : Legal (widen P s)) (hr : r ≤ s) :
    Legal (widen P r) where
  sound i := (P i).sound_mono (h.sound i) (hr i)
  disjoint {i j} hn := (h.disjoint hn).mono
    ((P i).disk_mono (hr i)) ((P j).disk_mono (hr j))

theorem Legal.widen_down (h : Legal P) (hr : r ≤ 0) : Legal (widen P r) :=
  Legal.widen_mono (by simpa) hr

theorem Legal.puff_widen (h : Legal (puff P w)) (hr : ∀ i, r i ≤ w) :
    Legal (widen P r) :=
  Legal.widen_mono (s := fun _ => w) h hr

theorem Legal.puff_mono (h : Legal (puff P w)) (ht : t ≤ w) : Legal (puff P t) :=
  h.puff_widen (r := fun _ => t) (fun _ => ht)

theorem Legal.puff_base (h : Legal (puff P w)) (hw : 0 ≤ w) : Legal P := by
  simpa using h.puff_mono hw

theorem Legal.buffer [Finite ι] [T2Space S] (h : Legal P) :
    ∃ w > (0 : ℝ), Legal (puff P w) := by
  have hs : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ i, (puff P w i).sound :=
    eventually_all.mpr fun i => (h.sound i).buffer_sound
  have hd : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ i j, i ≠ j → Disjoint (puff P w i).disk (puff P w j).disk := by
    simp only [eventually_all]
    exact fun i j hn => (h.sound i).buffer_disjoint (h.sound j) (h.disjoint hn)
  exact ((hs.and hd).mono fun _ h => ⟨h.1, fun i j => h.2 i j⟩).exists_gt

theorem Legal.width (h : Legal (puff P w)) (hw : 0 < w) (i : ι) : Width P i w where
  pos := hw
  sound := h.sound _
  clear j hn := (h.disjoint hn.symm).mono (puff P w i).core_subset_disk ((P j).disk_subset_add hw.le)

theorem Width.mono (h : Width P i w) (ht : 0 < t) (htw : t ≤ w) : Width P i t where
  pos := ht
  sound := (P i).sound_mono h.sound htw
  clear j hn := (h.clear j hn).mono_left ((P i).core_mono htw)

theorem mem_ocean {x : S} : x ∈ ocean P ↔ ∀ i, x ∉ (P i).disk := by
  simp [ocean]

theorem mem_sea {x : S} : x ∈ sea P ↔ ∀ i, x ∉ (P i).core := by
  simp [sea]

theorem ocean_subset_sea : ocean P ⊆ sea P := fun _ hx =>
  mem_sea.mpr fun i hm => mem_ocean.mp hx i ((P i).core_subset_disk hm)

theorem Legal.isOpen_ocean [Finite ι] [T2Space S] (h : Legal P) : IsOpen (ocean P) :=
  (isClosed_iUnion_of_finite fun i => (h.sound i).closed).isOpen_compl

theorem Legal.isClosed_sea (h : Legal P) : IsClosed (sea P) :=
  (isOpen_iUnion fun i => (h.sound i).core_open).isClosed_compl

theorem Width.read_ocean (h : Width P i w) (ht : t ∈ Ioo (0 : ℝ) w)
    (z : Circle) : (P i).read t z ∈ ocean P := by
  rw [mem_ocean]
  intro j
  obtain rfl | hn := eq_or_ne j i
  · exact ((P j).sound_mono h.sound ht.2.le).read_not_disk ht.1 z
  · exact disjoint_left.mp (h.clear j hn) ((P i).read_core ht.2 z)

theorem Width.read_sea (h : Width P i w) (hp : Legal P) (ht : t ∈ Icc (0 : ℝ) w)
    (z : Circle) : (P i).read t z ∈ sea P := by
  exact hp.isClosed_sea.mem_of_frequently_of_tendsto
    (show ∃ᶠ t in 𝓝 t, (P i).read t z ∈ sea P from by
      have hh : t ∈ closure (Ioo (0 : ℝ) w) := by rwa [closure_Ioo h.pos.ne]
      exact (mem_closure_iff_frequently.mp hh).mono fun _ ht => ocean_subset_sea (h.read_ocean ht z))
    (((P i).sound_mono h.sound ht.2).continuousAt_read z |>.comp
      (f := fun t => (t, z)) (by fun_prop))

theorem mem_bay_center (P : ι → Port S) (i : ι) : (P i).center ∈ bay P :=
  ⟨i, mem_connectedComponent⟩

theorem bay_clopen (P : ι → Port S) : IsClopen (bay P) := by
  let := ChartedSpace.locallyPathConnectedSpace ℂ S
  have aux (x : S) : ∀ᶠ y in 𝓝 x, y ∈ bay P ↔ x ∈ bay P := by
    filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := x))]
      with y hy
    simp only [bay, mem_ofPred_eq, connectedComponent_eq hy]
  exact ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx =>
    (aux x).mono fun _ h => h.not.mpr hx),
    isOpen_iff_mem_nhds.mpr fun x hx => (aux x).mono fun _ h => h.mpr hx⟩

theorem Loaded.bay (h : Loaded P) : SurfaceEnergy.bay P = univ :=
  eq_univ_of_forall h

theorem Legal.disk_bay (hp : Legal P) (i : ι) : (P i).disk ⊆ bay P :=
  (hp.sound i).component.trans ((bay_clopen P).connectedComponent_subset
    (mem_bay_center _ _))

theorem Width.disk_bay (h : Width P i w) : ((P i).add w).disk ⊆ bay P :=
  h.sound.component.trans ((bay_clopen P).connectedComponent_subset
    (mem_bay_center _ _))

theorem Width.read_bay (h : Width P i w) (ht : t ≤ w) (z : Circle) :
    (P i).read t z ∈ bay P :=
  h.disk_bay ((P i).read_disk ht z)

section compare

variable [IsSurface S] [CompactSpace S] [Finite ι]

theorem SH.le_ocean {f : S → ℝ} (h : SH f (ocean P)) (hp : Legal P)
    (hc : Continuous f) {A : ℝ} (hb : ∀ i, ∀ x ∈ (P i).disk, f x ≤ A)
    (x : S) (hx : x ∈ bay P) :
    f x ≤ A := by
  apply h.le_open hp.isOpen_ocean hc
  · intro y _ hy
    obtain ⟨i, hi⟩ := not_forall_not.mp (mt mem_ocean.mpr hy)
    exact hb i y hi
  · obtain ⟨i, hi⟩ := hx
    exact ⟨_, hi, hb _ _ (P i).center_mem_disk⟩

variable {X : Type*} [MetricSpace X] [WSpace X]
  {a b : ι → X} {f g : S → X}

theorem Filled.compare (hf : Filled P a f) (hp : Legal P) (hg : Filled P b g)
    {d : ι → ℝ} {u : S → ℝ} (hu : Filled P d u) (h : ∀ i, dist (a i) (b i) ≤ d i)
    (x : S) (hx : x ∈ bay P) :
    dist (f x) (g x) ≤ u x := by
  refine sub_nonpos.mp (((hf.weakHarmonic.sh_dist hg.weakHarmonic).sub hu.weakHarmonic).le_ocean hp
    ((hf.continuous.dist hg.continuous).sub hu.continuous) (fun i x hx => ?_) x hx)
  rw [hf.eq i hx, hg.eq i hx, hu.eq i hx]
  exact sub_nonpos.mpr (h i)

theorem Filled.dist_le (hf : Filled P a f) (hp : Legal P) (hg : Filled P b g)
    {D : ℝ} (h : ∀ i, dist (a i) (b i) ≤ D) (x : S) (hx : x ∈ bay P) :
    dist (f x) (g x) ≤ D :=
  hf.compare hp hg (filled_const D) h x hx

theorem Filled.max (hf : Filled P a f) (hp : Legal P) {p : X}
    {D : ℝ} (h : ∀ i, dist (a i) p ≤ D) (x : S) (hx : x ∈ bay P) :
    dist (f x) p ≤ D :=
  hf.dist_le hp (filled_const _) h x hx

theorem Filled.unique (hf : Filled P a f) (hp : Legal P) (hg : Filled P a g) :
    EqOn f g (bay P) :=
  fun x hx => dist_le_zero.mp (hf.dist_le hp hg (by simp) x hx)

theorem Filled.flat (hf : Filled P a f) (hp : Legal P) {x : S} (hx : x ∉ bay P) :
    ∀ y ∈ connectedComponent x, f y = f x := by
  intro y hy
  refine dist_le_zero.mp ((hf.weakHarmonic.sh_dist (WeakHarmonic.const (f x))).le_open hp.isOpen_ocean
    (hf.continuous.dist continuous_const) y (fun z hz h => ?_)
    ⟨x, by rw [← connectedComponent_eq hy]; exact mem_connectedComponent, by simp⟩)
  obtain ⟨i, hi⟩ := not_forall_not.mp (mt mem_ocean.mpr h)
  have := (bay_clopen P).connectedComponent_subset (hp.disk_bay i hi)
  rw [← connectedComponent_eq hz, ← connectedComponent_eq hy] at this
  exact (hx (this mem_connectedComponent)).elim

end compare

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

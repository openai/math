module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.CollarComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.Basic

/-!
# Comparing at translated points

*Arithmetic estimates* C.8. Lipschitz estimates by translation, with uniformity
built in as we vary port levels within fixed bounds, and vary data
and targets.

Use a single global immersion on a neighborhood of the sea (on
components with ports), even when taking the smallest of the levels.
In a compact tube near the diagonal, set a strike proportional
to the data diameter times distance in the immersion coordinate.
For suitably large constant, comparison is known (a) if either point
is in a port, by the depth barrier; (b) near the tube edge,
by global oscillation bound. Thus it holds throughout: if a tester
has positive max, take among maximizers one with first coordinate
furthest right. Now contradict this by local simultaneous translation
in the immersion coordinate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

namespace TranslatedPoints

variable [IsSurface S]
universe u

private theorem inverse {g : S → ℂ} {x : S} (hg : MeromorphicJets.Coord g x) :
    ∃ e : ℂ → S, e (g x) = x ∧
      (∀ᶠ y in 𝓝 x, e (g y) = y) ∧
      ∀ᶠ z in 𝓝 (g x), HolAt e z ∧ g (e z) = z := by
  obtain ⟨c, h0, rfl⟩ := Tile.exists_center x
  have ha := holAt_iff_analyticAt.mp (hg.1.comp _ (c.hol h0))
  obtain ⟨v, hv, hj⟩ := hg.2
  obtain ⟨s, hs, ho, hz⟩ := _root_.mem_nhds_iff.mp (inter_mem
    (inter_mem (c.open_source.mem_nhds h0) (c.continuousAt h0 hv))
    ha.eventually_analyticAt)
  let d := Tile.ofInjOn (g ∘ c) s ho
    (hj.comp (c.toOpenPartialHomeomorph.injOn.mono fun _ h => (hs h).1.1)
      (fun _ h => (hs h).1.2))
    (fun _ h => holAt_iff_analyticAt.mpr (hs h).2)
  refine ⟨c ∘ d.symm, congrArg c (d.left_inv hz), ?_, ?_⟩
  · rw [← c.map_nhds_eq h0, eventually_map]
    exact (ho.eventually_mem hz).mono fun _ hw => congrArg c (d.left_inv hw)
  · exact (d.open_target.eventually_mem (d.map_source hz)).mono fun _ hw =>
      ⟨(c.hol (hs (d.map_target hw)).1.1).comp _ (d.hol_symm hw), d.right_inv hw⟩

private theorem shift {g : S → ℂ} {x : S} (hg : MeromorphicJets.Coord g x)
    {s : Set S} (hs : s ∈ 𝓝 x) :
    ∃ f : ℂ → S, f 0 = x ∧
      ∀ᶠ z in 𝓝 0, HolAt f z ∧ f z ∈ s ∧ g (f z) = g x + z := by
  obtain ⟨e, he, -, h⟩ := inverse hg
  let q := fun z => g x + z
  have hq : Tendsto q (𝓝 0) (𝓝 (g x)) := by
    simpa using tendsto_const_nhds.add (b := (0 : ℂ)) (a := g x) tendsto_id
  refine ⟨e ∘ q, by simp [q, he], ?_⟩
  rw [← he] at hs
  filter_upwards [hq.eventually h, hq (h.self_of_nhds.1.continuousAt hs)] with z hz hz'
  exact ⟨hz.1.comp _ (holAt_iff_analyticAt.mpr (by unfold q; fun_prop)), hz', hz.2⟩

private theorem rightEdge {f : ℂ → ℝ} {s : Set ℂ} (hs : s ∈ 𝓝 0)
    (hf : SH f s) (h : ∀ z ∈ s, f z ≤ f 0) :
    ∃ z ∈ s, f z = f 0 ∧ 0 < z.re := by
  have he := hf.of_localMax (mem_interior_iff_mem_nhds.mpr hs) (mem_of_superset hs h)
  have ht := Complex.continuous_ofReal.tendsto 0
  rw [Complex.ofReal_zero] at ht
  obtain ⟨x, hx, hz⟩ := (ht.eventually ((eventually_mem_set.mpr hs).and he)).exists_gt
  exact ⟨x, hz.1, hz.2, hx⟩

/-- Propagation from the edge of a compact tube, by simultaneous translation. -/
private theorem propagate {X : Type u} [MetricSpace X] [WSpace X] [DiskSpace X]
    {g : S → ℂ} {K : Set (S × S)} (hk : IsCompact K)
    (hg : ∀ p ∈ K, MeromorphicJets.Coord g p.1 ∧ MeromorphicJets.Coord g p.2)
    {u : S → X} (cu : Continuous u)
    {s : Set S} (hs : IsOpen s) (hu : WeakHarmonic u s)
    {c : X → X → ℝ → ℝ} (hc : Tester c)
    (L : ℝ)
    (bd : ∀ p ∈ K, (p ∈ interior K ∧ p.1 ∈ s ∧ p.2 ∈ s) ∨
      c (u p.1) (u p.2) (L * dist (g p.1) (g p.2)) ≤ 0)
    (b) (hb : b ∈ K) :
    c (u b.1) (u b.2) (L * dist (g b.1) (g b.2)) ≤ 0 := by
  let F := fun p : S × S => c (u p.1) (u p.2) (L * dist (g p.1) (g p.2))
  have cf : ContinuousOn F K := fun p hp => by
    have h₁ := (hg p hp).1.1.continuousAt.comp continuous_fst.continuousAt
    have h₂ := (hg p hp).2.1.continuousAt.comp continuous_snd.continuousAt
    exact (hc.continuous.continuousAt.comp
      ((cu.comp continuous_fst).continuousAt.prodMk
        ((cu.comp continuous_snd).continuousAt.prodMk
          (continuousAt_const.mul (h₁.dist h₂))))).continuousWithinAt
  obtain ⟨m, hm, h⟩ := hk.exists_isMaxOn ⟨b,hb⟩ cf
  have ch : IsCompact (K ∩ F ⁻¹' {F m}) :=
    hk.of_isClosed_subset (cf.preimage_isClosed_of_isClosed hk.isClosed isClosed_singleton)
      inter_subset_left
  obtain ⟨p, ⟨hp, ep : F p = F m⟩, hmax⟩ :=
    ch.exists_isMaxOn (f := fun p => (g p.1).re) ⟨m, hm, rfl⟩ (fun q hq =>
      (Complex.continuous_re.continuousAt.comp
        ((hg q hq.1).1.1.continuousAt.comp continuous_fst.continuousAt)).continuousWithinAt)
  refine ((h hb).trans_eq ep.symm).trans ?_
  rcases bd p hp with ⟨hi, h₁, h₂⟩ | hp'
  swap; · exact hp'
  exfalso
  obtain ⟨x, ex, hx⟩ := shift (hg p hp).1 (hs.mem_nhds h₁)
  obtain ⟨y, ey, hy⟩ := shift (hg p hp).2 (hs.mem_nhds h₂)
  let q := fun z => (x z, y z)
  have eq : q 0 = p := Prod.ext ex ey
  have cq : ContinuousAt q 0 :=
    hx.self_of_nhds.1.continuousAt.prodMk hy.self_of_nhds.1.continuousAt
  have hq : q ⁻¹' K ∈ 𝓝 0 := cq (mem_interior_iff_mem_nhds.mp (eq.symm ▸ hi))
  have hn := inter_mem hq (inter_mem hx hy)
  obtain ⟨z, hz, e, hr⟩ := rightEdge (f := F ∘ q) hn (by
    unfold F q Function.comp
    refine hc.sh (hu.comp_hol (fun _ hz => hz.2.1.1) (fun _ hz => hz.2.1.2.1))
      (hu.comp_hol (fun _ hz => hz.2.2.1) (fun _ hz => hz.2.2.2.1))
      ((WeakHarmonic.const (L * dist (g p.1) (g p.2))).congr (fun z hz => ?_))
    rw [hz.2.1.2.2, hz.2.2.2.2, dist_add_right])
    (fun _ hz => by rw [Function.comp_apply (x := 0), eq, ep]; exact h hz.1)
  have hz' : (g (x z)).re ≤ _ := hmax (show q z ∈ _ from
    ⟨hz.1, by rw [Function.comp_apply, Function.comp_apply, eq, ep] at e; exact e⟩)
  rw [hz.2.1.2.2, Complex.add_re] at hz'
  linarith

variable {ι : Type} {P : ι → Port S} {h : ℝ}

/-- A family of fillings with controlled radii and diameter. -/
structure Experiment (P : ι → Port S) (h : ℝ) where
  r : ι → ℝ
  range (i) : r i ∈ Icc h (3*h)
  X : Type u
  [mx : MetricSpace X]
  [wx : WSpace X]
  [dx : DiskSpace X]
  c : X → X → ℝ → ℝ
  test : Tester c
  a : ι → X
  f : S → X
  filled : Filled (widen P r) a f
  D : ℝ
  pos : 0 ≤ D
  diam (i j) : c (a i) (a j) D ≤ 0

attribute [instance] Experiment.mx Experiment.wx Experiment.dx

section
omit [IsSurface S]

/-- Comparison at a multiple of a test diameter, uniformly for all experiments. -/
def Budget (P : ι → Port S) (h : ℝ) (x y : S) (t : ℝ) : Prop :=
  ∀ e : Experiment.{u} P h, e.c (e.f x) (e.f y) (e.D * t) ≤ 0

theorem Budget.mono {x y : S} {s t : ℝ} (hb : Budget.{u} P h x y s)
    (hle : s ≤ t) : Budget.{u} P h x y t :=
  fun e => e.test.relax (hb e) (mul_le_mul_of_nonneg_left hle e.pos)

/-- Buffer condition: levels may vary from h to 3h, with extra h to spare. -/
structure Rig (P : ι → Port S) (h : ℝ) : Prop where
  pos : 0 < h
  legal : Legal (puff P (4*h))

namespace Rig

variable (r : Rig P h)
include r

theorem base : Legal P :=
  r.legal.puff_base (mul_nonneg (by norm_num) r.pos.le)

theorem outer (e : Experiment P h) :
    Legal (puff (widen P e.r) h) := by
  change Legal (widen (widen P e.r) fun _ => h)
  rw [widen_widen]
  exact r.legal.puff_widen fun i => by simp; linarith [(e.range i).2]

theorem widened (e : Experiment P h) :
    Legal (widen P e.r) :=
  (r.outer e).puff_base r.pos.le

private theorem coatRoom (e : Experiment P h) (i : ι) :
    Width (widen P e.r) i (4*h - e.r i) := by
  have e₀ : (widen P e.r i).add (4*h - e.r i) = puff P (4*h) i := by
    simp [widen, puff, Port.add_add]
  have hr (j) : e.r j < 4*h := by linarith [(e.range j).2, r.pos]
  exact ⟨sub_pos.mpr (hr _), e₀ ▸ r.legal.sound i, fun j hj => by
    rw [e₀]
    exact (r.legal.disjoint hj.symm).mono
      (puff P (4*h) i).core_subset_disk ((P j).disk_mono (hr j).le)⟩

private theorem coatClear (e : Experiment P h) (i : ι) {x : S}
    (hx : x ∈ (puff P (4*h) i).disk)
    (hn : x ∉ ocean (widen P e.r)) : x ∈ (widen P e.r i).disk := by
  obtain ⟨j, hj⟩ := not_forall_not.mp (mt mem_ocean.mpr hn)
  obtain rfl | hij := eq_or_ne i j
  · exact hj
  exact (disjoint_left.mp (r.legal.disjoint hij) hx
    ((P j).disk_mono (by linarith [(e.range j).2, r.pos]) hj)).elim

private theorem coatDepth (e : Experiment P h) (i : ι) {x : S}
    (hx : x ∈ sea P) (hd : x ∈ (widen P e.r i).disk) :
    (P i).depth x ≤ e.r i :=
  ((show ((P i).add (e.r i)).sound from (r.widened e).sound i).maps_depth
    (r.pos.le.trans (e.range i).1) ⟨hd, mem_sea.mp hx i⟩).2

end Rig

end

def Experiment.op (e : Experiment P h) : Experiment P h :=
  { e with c := fun x y => e.c y x
           test := e.test.swap
           diam := fun i j => e.diam j i }

variable [CompactSpace S] [Finite ι]

namespace Rig

variable (r : Rig P h)
include r

theorem global {x y : S} (hx : x ∈ bay P) (hy : y ∈ bay P) :
    Budget.{u} P h x y 1 :=
  fun e => (mul_one e.D).symm ▸ e.test.broad (r.widened e) e.filled e.diam hx hy

/-- Comparison within a common collar if one point in the hole. -/
private theorem crosses (e : Experiment P h) (i : ι) {x y : S}
    (hx : x ∈ sea P) (hd : x ∈ (puff P (4*h) i).disk)
    (hy : y ∈ (puff P (4*h) i).disk)
    (hn : x ∉ ocean (widen P e.r))
    {B : ℝ} (hb : dist ((P i).depth y) ((P i).depth x) / h ≤ B) :
    e.c (e.f x) (e.f y) (e.D * B) ≤ 0 := by
  have hB := mul_nonneg e.pos ((div_nonneg dist_nonneg r.pos.le).trans hb)
  have hd' := r.coatClear e i hd hn
  rw [e.filled.eq i hd']
  by_cases hy' : y ∈ (widen P e.r i).disk
  · rw [e.filled.eq i hy']
    exact e.test.relax (e.test.self _) hB
  have hw := r.coatRoom e i
  obtain ⟨t, ht, z, rfl⟩ := hw.sound.exists_read hw.pos.le (x := y)
    (by simpa [widen, puff, Port.add_add] using hy)
    (fun hi => hy' ((widen P e.r i).core_subset_disk hi))
  have d := ((widen P e.r i).sound_mono hw.sound ht.2).depth_read z
  rw [widen_apply, Port.depth_add] at d
  refine e.test.relax (e.test.begins (r.widened e) e.filled e.diam hw ht z)
    (mul_le_mul_of_nonneg_left (le_trans ?_ hb) e.pos)
  refine div_le_div₀ dist_nonneg ?_ r.pos (by linarith [(e.range i).2])
  rw [Real.dist_eq, widen_apply]
  exact (le_trans (by linarith [r.coatDepth e i hx hd']) (le_abs_self _))

omit r [CompactSpace S] [Finite ι] in
private theorem depthLip (i : ι) {g : S → ℂ} {x : S} (hg : MeromorphicJets.Coord g x)
    (hx : x ∈ sea P) (ht : x ∈ (P i).tile.target) :
    ∃ B : ℝ≥0, ∃ v ∈ 𝓝 x, ∀ y ∈ v, ∀ z ∈ v,
      dist ((P i).depth y) ((P i).depth z) ≤ B * dist (g y) (g z) := by
  obtain ⟨e, he, el, hol⟩ := inverse hg
  let t := (P i).tile
  have hx' : t.symm (e (g x)) ≠ 0 := by
    rw [he]
    intro h
    apply mem_sea.mp hx i
    rw [← t.right_inv ht, h]
    exact (P i).center_mem_core
  have hd := holAt_iff_analyticAt.mp
    ((t.hol_symm (show e (g x) ∈ t.target by rwa [he])).comp _ hol.self_of_nhds.1)
  have hf := (hd.harmonicAt_log_norm hx').sub
    (InnerProductSpace.harmonicAt_const (P i).level)
  obtain ⟨B, k, hk, hl⟩ := (hf.1.of_le (by decide)).exists_lipschitzOnWith
  refine ⟨B, _, inter_mem el (hg.1.continuousAt hk), fun y hy z hz => ?_⟩
  simpa [show e (g y) = y from hy.1, show e (g z) = z from hz.1, t, Port.depth] using hl.dist_le_mul _ hy.2 _ hz.2

/-- Local edge estimate near the diagonal. -/
private theorem touches {x : S} (hx : x ∈ sea P) {g : S → ℂ} (hg : MeromorphicJets.Coord g x) :
    ∃ C : ℝ, ∃ v ∈ 𝓝 x, ∀ y ∈ v, ∀ z ∈ v, y ∈ sea P →
      ∀ e : Experiment.{u} P h, y ∉ ocean (widen P e.r) →
      e.c (e.f y) (e.f z) (e.D * C * dist (g y) (g z)) ≤ 0 := by
  by_cases hx₀ : x ∈ ocean (puff P (3*h))
  · have ho := (r.legal.puff_mono (by linarith [r.pos] : 3*h ≤ 4*h)).isOpen_ocean
    exact ⟨0, _, ho.mem_nhds hx₀, fun y hy _ _ _ e hn => (hn (mem_ocean.mpr fun i hi =>
      mem_ocean.mp hy i ((P i).disk_mono (e.range i).2 hi))).elim⟩
  obtain ⟨i, hi⟩ := not_forall_not.mp (mt mem_ocean.mpr hx₀)
  have hx' : x ∈ (puff P (4*h) i).core :=
    (P i).disk_subset_core (by linarith [r.pos]) hi
  have hn : (puff P (4*h) i).disk ∈ 𝓝 x :=
    mem_of_superset ((r.legal.sound i).core_open.mem_nhds hx')
      (puff P (4*h) i).core_subset_disk
  obtain ⟨B, _, hk, hB⟩ := depthLip i hg hx
    ((r.legal.sound i).disk_target (mem_of_mem_nhds hn))
  refine ⟨B / h, _, inter_mem hn hk,
    fun y hy z hz hys e he => ?_⟩
  rw [mul_assoc, div_mul_eq_mul_div]
  exact r.crosses e i hys hy.1 hz.1 he
    (div_le_div_of_nonneg_right (by rw [dist_comm]; exact hB _ hy.2 _ hz.2) r.pos.le)

end Rig

private theorem calibrate {Y : Type*} [TopologicalSpace Y] {k : Set Y}
    (hk : IsCompact k) (p : ℝ → Y → Prop)
    (mono : ∀ ⦃a b y⦄, a ≤ b → p a y → p b y)
    (hl : ∀ y ∈ k, ∃ a, ∀ᶠ z in 𝓝 y, z ∈ k → p a z) :
    ∃ a, 0 < a ∧ ∀ y ∈ k, p a y := by
  let O (a : ℝ) := interior {z | z ∈ k → p a z}
  have m : Monotone O := fun _ _ h => interior_mono fun _ ha hz => mono h (ha hz)
  have co : k ⊆ ⋃ a, O a := by
    intro y hy
    obtain ⟨a, ha⟩ := hl y hy
    exact mem_iUnion.mpr ⟨a, mem_interior_iff_mem_nhds.mpr ha⟩
  obtain ⟨a, ha⟩ := hk.elim_directed_cover O (fun _ => isOpen_interior) co m.directed_le
  exact ⟨max a 1, one_pos.trans_le (le_max_right ..),
    fun y hy => mono (le_max_left ..) (interior_subset (ha hy) hy)⟩

namespace Rig

variable (r : Rig P h)
include r

/-- Select tube, calibrate edge bounds and propagate to whole tube. -/
private theorem from_coord {g : S → ℂ} {t : Set S}
    (ht : t = sea P ∩ bay P) (hg : ∀ x ∈ t, MeromorphicJets.Coord g x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ t, ∀ᶠ p : S × S in 𝓝 (x,x),
      p.1 ∈ t → p.2 ∈ t → Budget.{u} P h p.1 p.2 (C * dist (g p.1) (g p.2)) := by
  have hcl : IsClosed t := ht.symm ▸ r.base.isClosed_sea.inter (bay_clopen P).1
  have ins {x} (hx : x ∈ t) : x ∈ sea P ∧ x ∈ bay P :=
    show x ∈ sea P ∩ bay P from ht ▸ hx
  let diag := (fun x => (x,x)) '' t
  have hd : IsCompact diag := hcl.isCompact.image (continuous_id.prodMk continuous_id)
  have hs : {p : S × S | g p.1 = g p.2 → p.1 = p.2} ∈ 𝓝ˢ diag := by
    rw [mem_nhdsSet_iff_forall]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨_, hn, hj⟩ := (hg x hx).2
    exact mem_of_superset (prod_mem_nhds hn hn) (fun _ hp => hj hp.1 hp.2)
  obtain ⟨U, ho, hdu, sep⟩ := hd.exists_isOpen_closure_subset hs
  let k := (t ×ˢ t) ∩ closure U
  have hk : IsCompact k := ((hcl.prod hcl).inter isClosed_closure).isCompact
  let d := fun p : S × S => dist (g p.1) (g p.2)
  let ok (C : ℝ) (p : S × S) : Prop :=
    ∀ e : Experiment.{u} P h,
      (p ∈ U ∧ p ∈ ocean (widen P e.r) ×ˢ ocean (widen P e.r)) ∨
        e.c (e.f p.1) (e.f p.2) (e.D * C * d p) ≤ 0
  have m {a b p} (h : a ≤ b) (hp : ok a p) : ok b p :=
    fun e => (hp e).imp_right fun hh => e.test.relax hh
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h e.pos) dist_nonneg)
  have loc : ∀ p ∈ k, ∃ C, ∀ᶠ q in 𝓝 p, q ∈ k → ok C q := by
    rintro ⟨x,y⟩ ⟨⟨hx,hy⟩,hu⟩
    change x ∈ t at hx
    change y ∈ t at hy
    obtain rfl | hne := eq_or_ne x y
    · obtain ⟨C, _, hn, hb⟩ := r.touches.{u} (ins hx).1 (hg x hx)
      refine ⟨C, ?_⟩
      filter_upwards [ho.mem_nhds (hdu (mem_image_of_mem _ hx)), prod_mem_nhds hn hn]
        with q hq hqq hqk e
      by_cases h₁ : q.1 ∈ ocean (widen P e.r)
      · by_cases h₂ : q.2 ∈ ocean (widen P e.r)
        · exact .inl ⟨hq, h₁, h₂⟩
        right
        unfold d
        rw [dist_comm]
        exact hb _ hqq.2 _ hqq.1 (ins hqk.1.2).1 e.op h₂
      exact .inr (hb _ hqq.1 _ hqq.2 (ins hqk.1.1).1 e h₁)
    have dp : 0 < d (x,y) := dist_pos.mpr fun e => hne ((sep hu) e)
    have dc : ContinuousAt d (x,y) :=
      ((hg _ hx).1.continuousAt.comp continuous_fst.continuousAt).dist
        ((hg _ hy).1.continuousAt.comp continuous_snd.continuousAt)
    obtain ⟨δ, dpos, dlt⟩ := exists_between dp
    refine ⟨1 / δ, ?_⟩
    filter_upwards [dc.eventually (lt_mem_nhds dlt)] with q hq hqk e
    right
    rw [mul_assoc]
    apply (r.global (ins hqk.1.1).2 (ins hqk.1.2).2).mono _ e
    rw [div_mul_eq_mul_div, one_mul, one_le_div dpos]
    exact hq.le
  obtain ⟨C, hc, hd⟩ := calibrate hk ok (@m) loc
  refine ⟨C, hc, fun x hx => ?_⟩
  filter_upwards [ho.mem_nhds (hdu (mem_image_of_mem _ hx))] with p hp hp₁ hp₂ e
  rw [← mul_assoc]
  refine propagate hk (fun q hq => ⟨hg _ hq.1.1, hg _ hq.1.2⟩) e.filled.continuous
    (r.widened e).isOpen_ocean e.filled.weakHarmonic e.test _ (fun q hq => ?_) _ ⟨⟨hp₁, hp₂⟩,subset_closure hp⟩
  have ti {y : S} (hy : y ∈ t) (ho : y ∈ ocean (widen P e.r)) : t ∈ 𝓝 y := by
    rw [ht]
    have hy' : y ∈ ocean P := mem_ocean.mpr fun i hi =>
      mem_ocean.mp ho i ((P i).disk_subset_add (r.pos.le.trans (e.range i).1) hi)
    exact inter_mem (mem_of_superset (r.base.isOpen_ocean.mem_nhds hy') ocean_subset_sea)
      ((bay_clopen P).2.mem_nhds (ins hy).2)
  refine (hd q hq e).imp_left ?_
  rintro ⟨hu, h₁, h₂⟩
  exact ⟨mem_interior_iff_mem_nhds.mpr
    (inter_mem (prod_mem_nhds (ti hq.1.1 h₁) (ti hq.1.2 h₂))
      (mem_of_superset (ho.mem_nhds hu) subset_closure)), h₁, h₂⟩

variable [MeromorphicJets.ImmersionExistence]

/-- Local Lipschitz control in every tile. -/
theorem tile (c : Tile S) {z : ℂ} (hz : z ∈ c.source) :
    ∃ C : ℝ, ∃ k ∈ 𝓝 z, ∀ x ∈ k, ∀ y ∈ k,
      Budget.{u} P h (c x) (c y) (C * dist x y) := by
  by_cases hy : c z ∈ bay P
  swap
  · let := ChartedSpace.locallyPathConnectedSpace ℂ S
    refine ⟨0, _, c.continuousAt hz (isOpen_connectedComponent.mem_nhds mem_connectedComponent),
      fun x hx y hy' e => ?_⟩
    have he := e.filled.flat (r.widened e) (x := c z) hy
    rw [he _ hx, he _ hy', zero_mul, mul_zero]
    exact e.test.self _
  by_cases hz' : c z ∈ ocean P
  swap
  · obtain ⟨i, hi⟩ := not_forall_not.mp (mt mem_ocean.mpr hz')
    have hp := (r.legal.puff_mono (show h ≤ 4*h by linarith [r.pos])).sound i
    have hh : ((P i).add h).disk ∈ 𝓝 (c z) := mem_of_superset
      (hp.core_open.mem_nhds ((P i).disk_subset_core_add r.pos hi)) (puff P h i).core_subset_disk
    refine ⟨0, _, c.continuousAt hz hh, fun x hx y hy e => ?_⟩
    rw [e.filled.eq i ((P i).disk_mono (e.range i).1 hx),
      e.filled.eq i ((P i).disk_mono (e.range i).1 hy), zero_mul, mul_zero]
    exact e.test.self _
  let t := sea P ∩ bay P
  have ht : MeromorphicJets.ComponentwiseProper t := by
    refine ⟨(r.base.isClosed_sea.inter (bay_clopen P).1).isCompact, fun x h => ?_⟩
    obtain ⟨i, hi⟩ := (h mem_connectedComponent).2
    exact mem_sea.mp (h hi).1 i (P i).center_mem_core
  obtain ⟨g,hg⟩ := MeromorphicJets.ImmersionExistence.curve ht
  obtain ⟨C, hc, hm⟩ := r.from_coord.{u} rfl hg
  have hn : t ∈ 𝓝 (c z) := inter_mem
    (mem_of_superset (r.base.isOpen_ocean.mem_nhds hz') ocean_subset_sea)
    ((bay_clopen P).2.mem_nhds hy)
  have hz' := mem_of_mem_nhds hn
  obtain ⟨B, w, hw, hl⟩ := (holAt_iff_analyticAt.mp
    ((hg _ hz').1.comp z (c.hol hz))).contDiffAt.exists_lipschitzOnWith
  specialize hm _ hz'
  rw [nhds_prod_eq] at hm
  obtain ⟨v, hv, h⟩ := mem_prod_self_iff.mp hm
  refine ⟨C * B, _, inter_mem hw (c.continuousAt hz (inter_mem hv hn)),
    fun x hx y hy => ?_⟩
  rw [mul_assoc]
  exact (h (show (c x,c y) ∈ v ×ˢ v from ⟨hx.2.1,hy.2.1⟩) hx.2.2 hy.2.2).mono
    (mul_le_mul_of_nonneg_left (hl.dist_le_mul _ hx.1 _ hy.1) hc.le)

/-- Lipschitz control on a port's chart out to maximum enlargement. -/
theorem ports (i : ι) :
    let p := puff P (4*h) i
    let k := closedBall (0:ℂ) p.radius
    ∃ C > (0:ℝ), ∀ x ∈ k, ∀ y ∈ k,
      Budget.{u} P h (p.tile x) (p.tile y) (C * dist x y) := by
  intro p k
  let pred (C : ℝ) (z : ℂ × ℂ) := Budget.{u} P h (p.tile z.1) (p.tile z.2)
    (C * dist z.1 z.2)
  have m {a b z} (h : a ≤ b) (ha : pred a z) : pred b z :=
    ha.mono (mul_le_mul_of_nonneg_right h dist_nonneg)
  have loc : ∀ z ∈ k ×ˢ k, ∃ C, ∀ᶠ w in 𝓝 z, w ∈ k ×ˢ k → pred C w := by
    rintro ⟨x,y⟩ ⟨hx,-⟩
    obtain rfl | hn := eq_or_ne x y
    · obtain ⟨C, _, hc, hb⟩ := r.tile.{u} p.tile (r.legal.sound i hx)
      exact ⟨C, mem_of_superset (prod_mem_nhds hc hc) (fun _ hw _ => hb _ hw.1 _ hw.2)⟩
    obtain ⟨δ, hd, he⟩ := exists_between (dist_pos.mpr hn)
    refine ⟨1 / δ, ?_⟩
    filter_upwards [(continuous_dist.tendsto (x,y)).eventually (lt_mem_nhds he)]
      with w hw hk
    refine (r.global (r.legal.disk_bay i (mem_image_of_mem _ hk.1))
      (r.legal.disk_bay i (mem_image_of_mem _ hk.2))).mono ?_
    rw [div_mul_eq_mul_div, one_mul, one_le_div hd]
    exact hw.le
  have hk : IsCompact k := isCompact_closedBall ..
  obtain ⟨C, hc, h⟩ := calibrate (hk.prod hk) pred (@m) loc
  exact ⟨C, hc, fun x hx y hy => h (x,y) ⟨hx, hy⟩⟩

end Rig
end TranslatedPoints
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

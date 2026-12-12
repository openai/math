module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.WeakMaps
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CoordinateCharts
public import OAI.Analysis.Harmonic.Composition

/-!
# Local calculus on surfaces

For *Arithmetic estimates* §C. Prove pullback/locality and the maximum principle for
`SH` (continuous subharmonic functions), and a similar API for
`WeakHarmonic` (W maps). This is tilewise on open sets, though some
lemmas use the definitions on other sets too.

Also identify real W maps with harmonic functions.

Builds on and adapts PeriodRelations `Subharmonic`, `CAT.Disk` (including MP strategy
of `OAI.Analysis.Harmonic.Subharmonic.le_const` applied with components; compare also real
`Disk.Spec` volume harmonicity argument).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open OAI.Analysis.Harmonic
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

section real

open InnerProductSpace
variable {u : ℂ → ℝ} {s : Set ℂ}

theorem real_wHolo_iff_psh : WHolo u s ↔ Subharmonic u s ∧ Subharmonic (fun z => -u z) s := by
  constructor
  · intro h
    exact ⟨h.psh continuous_id' (fun _ => le_rfl),
      h.psh continuous_neg (fun _ => by rw [real_wCenter, integral_neg])⟩
  · rintro ⟨hp, hn⟩
    refine WHolo.of_interior hp.continuousOn fun φ hm hi v hv => ?_
    have hm' : AnalyticOnNhd ℂ φ (interior (closedBall 0 1)) := hm.mono interior_subset
    have hp' := (hp.comp hm.continuousOn hm' (hi.mono_right interior_subset)).le_avg one_pos
    have hn' := (hn.comp hm.continuousOn hm' (hi.mono_right interior_subset)).le_avg one_pos
    simp only [Function.comp, OAI.Analysis.Harmonic.avg_eq_integral_one, integral_neg] at hp' hn'
    simp_rw [real_wCenter, hv]
    exact le_antisymm (neg_le_neg_iff.mp hn') hp'

theorem real_wHolo_iff :
    WHolo u s ↔ ContinuousOn u s ∧ HarmonicOnNhd u (interior s) := by
  rw [real_wHolo_iff_psh]
  constructor
  · rintro ⟨hp, hn⟩
    refine ⟨hp.continuousOn, fun z hz => ?_⟩
    obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hz)
    have hv := OAI.Analysis.Harmonic.poisson.harmonicContOnCl ((hp.mono h).continuousOn.mono sphere_subset_closedBall)
    refine (harmonicAt_congr_nhds ?_).mpr (hv.harmonicOnNhd z (mem_ball_self hr))
    filter_upwards [closedBall_mem_nhds z hr] with w hw
    exact le_antisymm
      ((hp.mono h).le_harmonic_closedBall hr hv (fun _ hx => (OAI.Analysis.Harmonic.poisson.of_sphere hx).ge) w hw)
      (neg_le_neg_iff.mp ((hn.mono h).le_harmonic_closedBall hr hv.neg
        (fun _ hx => neg_le_neg (OAI.Analysis.Harmonic.poisson.of_sphere hx).le) w hw))
  · rintro ⟨hc, hh⟩
    exact ⟨.harmonic hc hh, .harmonic hc.neg hh.neg⟩

instance : DiskSpace ℝ where
  extend v := by
    have hc := (continuousOn_fill v).mono sphere_subset_closedBall
    refine ⟨_, real_wHolo_iff.mpr ⟨OAI.Analysis.Harmonic.poisson.continuousOn hc, ?_⟩,
        fun z => (OAI.Analysis.Harmonic.poisson.of_sphere z.property).trans (fill_circle _ _)⟩
    rw [interior_closedBall _ one_ne_zero]
    exact OAI.Analysis.Harmonic.poisson.harmonic hc

end real

variable {s s' : Set S} {t : Set T} {d : Set ℂ}
variable {X Y : Type*} [MetricSpace X] [WSpace X] [MetricSpace Y] [WSpace Y]

theorem tile_interior (c : Tile S) (s : Set S) :
    interior (c.source ∩ c ⁻¹' s) = c.source ∩ c ⁻¹' interior s := by
  rw [interior_inter, c.open_source.interior_eq, c.preimage_interior]

theorem continuousOn_of_tile [IsSurface S] {Z : Type*} [TopologicalSpace Z] {f : S → Z}
    (h : ∀ c : Tile S, ContinuousOn (f ∘ c) (c.source ∩ c ⁻¹' s)) :
    ContinuousOn f s := by
  apply continuousOn_of_locally_continuousOn
  intro x _
  let c := Tile.here x
  refine ⟨_, c.open_target, Tile.mem_here _, ((h c).comp
    (c.symm.continuousOn.mono inter_subset_right) ?_).congr ?_⟩
  · exact fun y hy => ⟨c.map_target hy.2, mem_preimage.mpr (by rw [c.right_inv hy.2]; exact hy.1)⟩
  · exact fun y hy => congrArg f (c.right_inv hy.2).symm

private theorem tile_factor [IsSurface S] {p : ℂ → S}
    (hp : ∀ z ∈ interior d, HolAt p z) (hm : MapsTo p d s)
    (z : ℂ) (hz : z ∈ interior d) :
    ∃ c : Tile S, ∃ q : ℂ → ℂ, ∃ k ∈ 𝓝 z, AnalyticOnNhd ℂ q k ∧
      MapsTo q k (c.source ∩ c ⁻¹' s) ∧ EqOn p (c ∘ q) k := by
  let c := Tile.here (p z)
  refine ⟨c, c.symm ∘ p, interior d ∩ p ⁻¹' c.target, inter_mem
    (isOpen_interior.mem_nhds hz)
    ((hp z hz).continuousAt (c.open_target.mem_nhds (Tile.mem_here _))), ?_, ?_, ?_⟩
  · exact fun w hw => holAt_iff_analyticAt.mp ((c.hol_symm hw.2).comp _ (hp w hw.1))
  · intro w hw
    exact ⟨c.map_target hw.2, mem_preimage.mpr (by
      rw [Function.comp_apply, c.right_inv hw.2]; exact hm (interior_subset hw.1))⟩
  · exact fun w hw => (c.right_inv hw.2).symm

namespace SH

variable {f g : S → ℝ}

theorem mono (h : SH f s) (hs : s' ⊆ s) : SH f s' :=
  fun c => (h c).mono fun _ hz => ⟨hz.1, hs hz.2⟩

theorem congr (h : SH f s) (he : EqOn g f s) : SH g s :=
  fun c => (h c).congr fun _ hz => he hz.2

theorem continuousOn [IsSurface S] (h : SH f s) : ContinuousOn f s :=
  continuousOn_of_tile fun c => (h c).continuousOn

theorem const (x : ℝ) : SH (fun _ => x) s :=
  fun _ => OAI.Analysis.Harmonic.Subharmonic.const x

-- Locality

theorem of_locally (hc : ContinuousOn f s)
    (h : ∀ x ∈ interior s, ∃ t ∈ 𝓝 x, SH f t) : SH f s := by
  intro c
  refine .of_locally (hc.comp (c.continuousOn.mono inter_subset_left) fun _ hz => hz.2) ?_
  rw [tile_interior]
  intro z hz
  obtain ⟨t, ht, hf⟩ := h _ hz.2
  exact ⟨_, inter_mem (c.open_source.mem_nhds hz.1) (c.continuousAt hz.1 ht), hf c⟩

theorem of_interior (hc : ContinuousOn f s) (hi : SH f (interior s)) : SH f s :=
  of_locally hc fun _ hx => ⟨_, isOpen_interior.mem_nhds hx, hi⟩

variable [IsSurface S]

theorem pull (h : SH f s) {p : ℂ → S}
    (hc : ContinuousOn p d) (hp : ∀ z ∈ interior d, HolAt p z) (hm : MapsTo p d s) :
    Subharmonic (f ∘ p) d := by
  refine .of_locally (h.continuousOn.comp hc hm) ?_
  intro z hz
  obtain ⟨c, q, k, hk, ha, he, heq⟩ := tile_factor hp hm z hz
  exact ⟨k, hk, ((h c).comp ha.continuousOn (ha.mono interior_subset) he).congr
    fun _ hz => congrArg f (heq hz)⟩

theorem pull_hol (h : SH f s) {p : ℂ → S}
    (hp : ∀ z ∈ d, HolAt p z) (hm : MapsTo p d s) :
    Subharmonic (f ∘ p) d :=
  h.pull (fun z hz => (hp z hz).continuousAt.continuousWithinAt)
    (fun z hz => hp z (interior_subset hz)) hm

theorem comp (h : SH f s) {p : T → S} (hc : ContinuousOn p t)
    (hp : ∀ x ∈ interior t, HolAt p x) (hm : MapsTo p t s) :
    SH (f ∘ p) t := by
  intro c
  refine h.pull (p := p ∘ c) (hc.comp (c.continuousOn.mono inter_subset_left)
    fun _ hz => hz.2) ?_ (fun _ hz => hm hz.2)
  rw [tile_interior]
  exact fun _ hz => (hp _ hz.2).comp _ (c.hol hz.1)

theorem comp_hol (h : SH f s) {p : T → S}
    (hp : ∀ x ∈ t, HolAt p x) (hm : MapsTo p t s) :
    SH (f ∘ p) t :=
  h.comp (fun x hx => (hp x hx).continuousAt.continuousWithinAt)
    (fun x hx => hp x (interior_subset hx)) hm

end SH

theorem sh_iff_psh {u : ℂ → ℝ} : SH u d ↔ Subharmonic u d := by
  constructor
  · intro h
    simpa using h Tile.refl
  · intro h c
    have ha : AnalyticOnNhd ℂ c (c.source ∩ c ⁻¹' d) := fun _ hz =>
      holAt_iff_analyticAt.mp (c.hol hz.1)
    exact h.comp ha.continuousOn (ha.mono interior_subset) fun _ hz => hz.2

namespace WeakHarmonic

variable {f g : S → X}

theorem mono (h : WeakHarmonic f s) (hs : s' ⊆ s) : WeakHarmonic f s' :=
  fun c => (h c).mono fun _ hz => ⟨hz.1, hs hz.2⟩

theorem congr (h : WeakHarmonic f s) (he : EqOn g f s) : WeakHarmonic g s :=
  fun c => (h c).congr fun _ hz => he.symm hz.2

theorem continuousOn [IsSurface S] (h : WeakHarmonic f s) : ContinuousOn f s :=
  continuousOn_of_tile fun c => (h c).continuousOn

theorem const (x : X) : WeakHarmonic (fun _ => x) s :=
  fun _ => WHolo.const x _

variable [DiskSpace X]

theorem of_locally (hc : ContinuousOn f s)
    (h : ∀ x ∈ interior s, ∃ t ∈ 𝓝 x, WeakHarmonic f t) : WeakHarmonic f s := by
  intro c
  refine .of_locally (hc.comp (c.continuousOn.mono inter_subset_left) fun _ hz => hz.2) ?_
  rw [tile_interior]
  intro z hz
  obtain ⟨t, ht, hf⟩ := h _ hz.2
  exact ⟨_, inter_mem (c.open_source.mem_nhds hz.1) (c.continuousAt hz.1 ht), hf c⟩

theorem of_interior (hc : ContinuousOn f s) (hi : WeakHarmonic f (interior s)) : WeakHarmonic f s :=
  of_locally hc fun _ hx => ⟨_, isOpen_interior.mem_nhds hx, hi⟩

variable [IsSurface S]

theorem pull (h : WeakHarmonic f s) {p : ℂ → S}
    (hc : ContinuousOn p d) (hp : ∀ z ∈ interior d, HolAt p z) (hm : MapsTo p d s) :
    WHolo (f ∘ p) d := by
  refine .of_locally (h.continuousOn.comp hc hm) ?_
  intro z hz
  obtain ⟨c, q, k, hk, ha, he, heq⟩ := tile_factor hp hm z hz
  exact ⟨k, hk, ((h c).comp ha.continuousOn (ha.differentiableOn.mono interior_subset) he).congr
    fun _ hz => congrArg f (heq hz).symm⟩

theorem pull_hol (h : WeakHarmonic f s) {p : ℂ → S}
    (hp : ∀ z ∈ d, HolAt p z) (hm : MapsTo p d s) :
    WHolo (f ∘ p) d :=
  h.pull (fun z hz => (hp z hz).continuousAt.continuousWithinAt)
    (fun z hz => hp z (interior_subset hz)) hm

theorem comp (h : WeakHarmonic f s) {p : T → S} (hc : ContinuousOn p t)
    (hp : ∀ x ∈ interior t, HolAt p x) (hm : MapsTo p t s) :
    WeakHarmonic (f ∘ p) t := by
  intro c
  refine h.pull (p := p ∘ c) (hc.comp (c.continuousOn.mono inter_subset_left)
    fun _ hz => hz.2) ?_ (fun _ hz => hm hz.2)
  rw [tile_interior]
  exact fun _ hz => (hp _ hz.2).comp _ (c.hol hz.1)

theorem comp_hol (h : WeakHarmonic f s) {p : T → S}
    (hp : ∀ x ∈ t, HolAt p x) (hm : MapsTo p t s) :
    WeakHarmonic (f ∘ p) t :=
  h.comp (fun x hx => (hp x hx).continuousAt.continuousWithinAt)
    (fun x hx => hp x (interior_subset hx)) hm

end WeakHarmonic

theorem weakHarmonic_iff_wHolo {u : ℂ → X} : WeakHarmonic u d ↔ WHolo u d := by
  constructor
  · intro h
    simpa using h Tile.refl
  · intro h c
    have ha : AnalyticOnNhd ℂ c (c.source ∩ c ⁻¹' d) := fun _ hz =>
      holAt_iff_analyticAt.mp (c.hol hz.1)
    exact h.comp ha.continuousOn (ha.differentiableOn.mono interior_subset) fun _ hz => hz.2

theorem WeakHarmonic.map {f : S → X} (h : WeakHarmonic f s) {g : X → Y} (hg : WMap g) :
    WeakHarmonic (g ∘ f) s :=
  fun c => (h c).map hg

theorem WeakHarmonic.sh_dist {f g : S → X} (h : WeakHarmonic f s) (g' : WeakHarmonic g s) :
    SH (fun x => dist (f x) (g x)) s :=
  fun c => (h c).psh_dist (g' c)

section
variable {u v : S → ℝ}

theorem weakHarmonic_iff_sh : WeakHarmonic u s ↔ SH u s ∧ SH (fun x => -u x) s :=
  ⟨fun h => ⟨fun c => (real_wHolo_iff_psh.mp (h c)).1,
    fun c => (real_wHolo_iff_psh.mp (h c)).2⟩,
    fun h c => real_wHolo_iff_psh.mpr ⟨h.1 c, h.2 c⟩⟩

theorem WeakHarmonic.sh (h : WeakHarmonic u s) : SH u s :=
  (weakHarmonic_iff_sh.mp h).1

theorem SH.add (h : SH u s) (g : SH v s) : SH (fun x => u x + v x) s :=
  fun c => (h c).add (g c)

theorem SH.nonneg_mul (h : SH u s) {a : ℝ} (ha : 0 ≤ a) : SH (fun x => a * u x) s :=
  fun c => (h c).nonneg_mul ha

theorem SH.sub (h : SH u s) (g : WeakHarmonic v s) : SH (fun x => u x - v x) s :=
  h.add (weakHarmonic_iff_sh.mp g).2

theorem WeakHarmonic.neg (h : WeakHarmonic u s) : WeakHarmonic (fun x => -u x) s :=
  weakHarmonic_iff_sh.mpr ⟨(weakHarmonic_iff_sh.mp h).2, h.sh.congr fun _ _ => neg_neg _⟩

theorem WeakHarmonic.add (h : WeakHarmonic u s) (g : WeakHarmonic v s) : WeakHarmonic (fun x => u x + v x) s :=
  weakHarmonic_iff_sh.mpr ⟨h.sh.add g.sh,
    (h.neg.sh.add g.neg.sh).congr fun _ _ => neg_add _ _⟩

theorem WeakHarmonic.sub (h : WeakHarmonic u s) (g : WeakHarmonic v s) : WeakHarmonic (fun x => u x - v x) s :=
  h.add g.neg

theorem WeakHarmonic.mul (h : WeakHarmonic u s) (a : ℝ) : WeakHarmonic (fun x => a * u x) s :=
  h.map (g := fun x => a * x)
    ⟨by fun_prop, fun u v huv => by rw [real_wCenter, real_wCenter, ← integral_const_mul,
      funext huv]⟩

theorem Filled.map {ι : Type} {P : ι → Port S} {a : ι → X} {f : S → X}
    (h : Filled P a f) {g : X → Y} (hg : WMap g) :
    Filled P (g ∘ a) (g ∘ f) where
  continuous := hg.continuous.comp h.continuous
  eq i _ hx := congrArg g (h.eq i hx)
  weakHarmonic := h.weakHarmonic.map hg

theorem filled_const {ι : Type} {P : ι → Port S} (x : X) :
    Filled P (fun _ => x) (fun _ => x) :=
  ⟨continuous_const, fun _ _ _ => rfl, WeakHarmonic.const x⟩

end

section

variable [IsSurface S] {f : S → ℝ}

theorem SH.of_localMax (h : SH f s) {x : S} (hs : x ∈ interior s)
    (hm : IsLocalMax f x) : ∀ᶠ y in 𝓝 x, f y = f x := by
  obtain ⟨c, hz, rfl⟩ := Tile.exists_center x
  rw [← c.map_nhds_eq hz, eventually_map]
  exact (h c).of_localMax (by rw [tile_interior]; exact ⟨hz, hs⟩)
    ((c.continuousAt hz).eventually hm)

/-- Flexible maximum principle: with K compact,
on the component of x require that high values on K
lie in the interior and satisfy a local MP. Seed excludes
the case of a high constant. -/
theorem le_of_plateau {K : Set S} (hk : IsCompact K) (hc : ContinuousOn f K) {x : S}
    (hx : x ∈ K) {a : ℝ}
    (hi : ∀ y ∈ connectedComponent x, y ∈ K → a < f y →
      y ∈ interior K ∧ (IsLocalMax f y → ∀ᶠ z in 𝓝 y, f z = f y))
    (seed : ∃ y ∈ connectedComponent x, y ∈ K → f y ≤ a) :
    f x ≤ a := by
  let := ChartedSpace.locallyPathConnectedSpace ℂ S
  by_contra! hx'
  let k := K ∩ connectedComponent x
  have hkc : IsCompact k := hk.inter_right isClosed_connectedComponent
  have xm : x ∈ k := ⟨hx, mem_connectedComponent⟩
  have c : ContinuousOn f k := hc.mono inter_subset_left
  obtain ⟨p, hp, h⟩ := hkc.exists_isMaxOn ⟨x, xm⟩ c
  have lt := hx'.trans_le (h xm)
  let P := k ∩ f ⁻¹' {f p}
  have he : IsOpen P := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨hy, he⟩
    change f y = f p at he
    obtain ⟨hyi, hh⟩ := hi y hy.2 hy.1 (he.symm ▸ lt)
    have hn : k ∈ 𝓝 y := inter_mem (mem_interior_iff_mem_nhds.mp hyi)
      (isOpen_connectedComponent.mem_nhds hy.2)
    specialize hh (mem_of_superset hn fun _ hz => (h hz).trans he.ge)
    exact inter_mem hn (hh.mono fun _ hz => hz.trans he)
  have hpcl : IsClopen P := ⟨c.preimage_isClosed_of_isClosed hkc.isClosed isClosed_singleton, he⟩
  obtain ⟨y, hy, hy'⟩ := seed
  rw [connectedComponent_eq hp.2] at hy
  have yp := hpcl.connectedComponent_subset (x := p) ⟨hp, rfl⟩ hy
  exact lt.not_ge (le_trans (show f y = f p from yp.2).ge (hy' yp.1.1))

theorem SH.le_const {K : Set S} (h : SH f K) (hk : IsCompact K) {x : S} (hx : x ∈ K) {a : ℝ}
    (hb : ∀ y ∈ connectedComponent x, y ∈ frontier K → f y ≤ a)
    (seed : ∃ y ∈ connectedComponent x, y ∈ K → f y ≤ a) :
    f x ≤ a := by
  refine le_of_plateau hk h.continuousOn hx (fun y he hy ha => ?_) seed
  have hi : y ∈ interior K := by
    by_contra h'
    exact ha.not_ge (hb y he ⟨subset_closure hy, h'⟩)
  exact ⟨hi, h.of_localMax hi⟩

theorem SH.le_open [CompactSpace S] (h : SH f s) (hs : IsOpen s)
    (hc : Continuous f) (x : S) {a : ℝ}
    (hb : ∀ y ∈ connectedComponent x, y ∉ s → f y ≤ a)
    (seed : ∃ y ∈ connectedComponent x, f y ≤ a) :
    f x ≤ a := by
  refine le_of_plateau isCompact_univ hc.continuousOn (mem_univ _)
    (fun y he _ ha => ⟨by simp, h.of_localMax ?_⟩)
    (by simpa using seed)
  rw [hs.interior_eq]
  exact not_not.mp fun h' => ha.not_ge (hb y he h')

end

/-! ### Hölder regularity on surfaces -/

section
variable {Z : Type*} [PseudoMetricSpace Z] {f : S → Z}

theorem Lip.exists_local (h : Lip f) (c : Tile S) {z : ℂ} (hz : z ∈ c.source) :
    ∃ K, ∃ s ∈ 𝓝 z, LipschitzOnWith K (f ∘ c) s := by
  rw [← c.open_source.nhdsWithin_eq hz]
  exact h c hz

theorem Lip.hold (h : Lip f) : Hold f := by
  intro c z hz
  obtain ⟨K, s, hn, hl⟩ := h.exists_local c hz
  exact ⟨K, 1, one_pos, s, hn, hl.holderOnWith⟩

theorem Hold.continuous [IsSurface S] (h : Hold f) : Continuous f := by
  rw [← continuousOn_univ]
  apply continuousOn_of_tile
  rintro c z ⟨hz, -⟩
  obtain ⟨_, _, hr, _, hn, hl⟩ := h c z hz
  exact ((hl.continuousOn hr).continuousAt hn).continuousWithinAt

theorem Lip.continuous [IsSurface S] (h : Lip f) : Continuous f :=
  h.hold.continuous

theorem hold_of_tile (c : Tile S) {p : ℂ → S} {z : ℂ} (hp : HolAt p z)
    (hx : p z ∈ c.target) {a : Set ℂ} (ha : a ∈ 𝓝 (c.symm (p z)))
    {K r : ℝ≥0} (hf : HolderOnWith K r (f ∘ c) a) :
    ∃ C, ∃ k ∈ 𝓝 z, HolderOnWith C r (f ∘ p) k := by
  have hq := holAt_iff_analyticAt.mp ((c.hol_symm hx).comp _ hp)
  obtain ⟨M, s, hs, hl⟩ := hq.contDiffAt.exists_lipschitzOnWith
  refine ⟨K * M ^ (r : ℝ), s ∩ (c.symm ∘ p) ⁻¹' a ∩ p ⁻¹' c.target, inter_mem
    (inter_mem hs (hq.continuousAt ha)) (hp.continuousAt (c.open_target.mem_nhds hx)), ?_⟩
  intro x hx y hy
  have h := hf.comp (hl.mono (inter_subset_left (t := (c.symm ∘ p) ⁻¹' a))).holderOnWith
      (fun _ hu => hu.2) x hx.1 y hy.1
  simp only [Function.comp_apply, c.right_inv hx.2, c.right_inv hy.2, mul_one] at h
  exact h

theorem Hold.comp_hol [IsSurface S] (h : Hold f) {p : T → S} (hp : Hol p) :
    Hold (f ∘ p) := by
  intro c z hz
  let d := Tile.here (p (c z))
  obtain ⟨K, r, hr, a, ha, hf⟩ := h d _ (d.map_target (Tile.mem_here _))
  obtain ⟨C, hC⟩ := hold_of_tile d ((hp _).comp z (c.hol hz)) (Tile.mem_here _) ha hf
  exact ⟨C, r, hr, hC⟩

theorem Lip.comp_hol [IsSurface S] (h : Lip f) {p : T → S} (hp : Hol p) :
    Lip (f ∘ p) := by
  intro c z hz
  let d := Tile.here (p (c z))
  obtain ⟨K, a, ha, hf⟩ := h.exists_local d (d.map_target (Tile.mem_here _))
  obtain ⟨C, k, hk, hC⟩ := hold_of_tile d ((hp _).comp z (c.hol hz))
    (Tile.mem_here _) ha hf.holderOnWith
  exact ⟨C, k, mem_nhdsWithin_of_mem_nhds hk, holderOnWith_one.mp hC⟩

end

/-! ### Reading -/

section

local notation "B" => ball (0 : ℂ) 1
local notation "D" => closedBall (0 : ℂ) 1

theorem weakHarmonic_fill [DiskSpace X] (u : C(Circle, X)) :
    WeakHarmonic (CAT.fill u) D :=
  weakHarmonic_iff_wHolo.mpr (wholo_fill u)

theorem weakHarmonic_disk {f : ℂ → X} (h : WeakHarmonic f D) :
    (∃ u : C(Circle, X), ∀ z : Circle, f z = u z) ∧
    ∀ u : C(Circle, X), (∀ z : Circle, f z = u z) → EqOn f (CAT.fill u) D :=
  ⟨⟨⟨_, h.continuousOn.comp_continuous continuous_subtype_val
    (fun z => sphere_subset_closedBall z.property)⟩, fun _ => rfl⟩,
    (weakHarmonic_iff_wHolo.mp h).eq_fill⟩

theorem weakHarmonic_iff_glimpse [DiskSpace X] [IsSurface S] (f : S → X) (s : Set S) :
    WeakHarmonic f s ↔ ContinuousOn f s ∧ ∀ x ∈ interior s, LocallyFilled f x := by
  constructor
  · intro h
    refine ⟨h.continuousOn, fun x hx => ?_⟩
    obtain ⟨c, hc, rfl, hs⟩ := Tile.exists_disk (mem_interior_iff_mem_nhds.mp hx)
      (show (0 : ℝ) < 2 by norm_num)
    have hd : D ⊆ c.source := by
      rw [hc]; exact closedBall_subset_ball (by norm_num)
    have h₀ := hd (mem_closedBall_self zero_le_one)
    have hz : c.symm (c 0) ∈ B := by simp [c.left_inv h₀]
    obtain ⟨⟨u, hu⟩, he⟩ := weakHarmonic_disk (h.comp_hol (fun _ hz => c.hol (hd hz))
      (fun _ hz => hs (c.map_source (hd hz))))
    have hc₀ := c.map_source h₀
    refine ⟨c, u, hc₀, hz, ?_⟩
    filter_upwards [c.eventually_right_inverse hc₀,
      c.symm.continuousAt hc₀ (isOpen_ball.mem_nhds hz)] with x e hx
    exact (congrArg f e.symm).trans (he u hu (ball_subset_closedBall hx))
  · rintro ⟨hc, h⟩
    apply WeakHarmonic.of_locally hc
    intro x hx
    obtain ⟨c, u, hm, hb, he⟩ := h x hx
    refine ⟨_, inter_mem (inter_mem (c.open_target.mem_nhds hm)
      (c.symm.continuousAt hm (isOpen_ball.mem_nhds hb))) he, ?_⟩
    exact ((weakHarmonic_fill u).comp_hol (fun _ hx => c.hol_symm hx.1.1)
      (fun _ hx => ball_subset_closedBall hx.1.2)).congr fun _ hx => hx.2

theorem closed_iff_disk (A : Set X) :
    WClosed A ↔ ∀ u : C(Circle, X), (∀ z, u z ∈ A) → MapsTo (CAT.fill u) D A := by
  constructor
  · intro h u hu z hz
    rcases disk_cases hz with hm | ⟨z, rfl⟩
    · rw [fill_eq hm]; exact h _ (fun _ => hu _)
    · rw [fill_circle]; exact hu _
  · intro h u hu; simpa using h u hu (mem_closedBall_self zero_le_one)

end

theorem hasStyle.{u,v} : WeakMapLaws.{u,v} := by
  refine ⟨?_, ?_, inferInstance, fun _ _ => real_wHolo_iff⟩
  · intro X _ _ _
    exact {
      disk u := ⟨fill_circle _, fill_zero _, weakHarmonic_fill _⟩
      locally := weakHarmonic_iff_glimpse
      plane _ _ := weakHarmonic_iff_wHolo.symm
      restrict hc hi := weakHarmonic_disk (.of_interior hc (by rwa [interior_closedBall _ one_ne_zero]))
      pre hc hp hm _ hf := hf.comp hc hp hm
      compare hf hg := hf.sh_dist hg
      closed := closed_iff_disk
    }
  · intro X _ _ _ Y _ _ _ f hf
    constructor
    · exact fun h u _ hz => h.fill_map u _ (fun _ => rfl) hz
    · intro h
      refine ⟨hf, fun u v hv => ?_⟩
      rw [← show (⟨f ∘ u, hf.comp u.continuous⟩ : C(Circle, Y)) = v from ContinuousMap.ext hv]
      simpa using h u (mem_closedBall_self zero_le_one)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

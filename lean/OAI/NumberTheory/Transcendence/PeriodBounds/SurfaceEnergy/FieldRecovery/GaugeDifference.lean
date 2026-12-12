module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.FluxPrecision

/-!
# Gauge difference rule

As in §C.9 of *Arithmetic estimates*.
We allow the fields after gauge transformation to take values in
a different target; and we don't require boundary continuity of
the gauge-transformed trials in the hypotheses.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

universe u v

variable {S : Type} [MetricSpace S] [ChartedSpace ℂ S]
  {X : Type u} [MetricSpace X] [Space X]
  {Y : Type v} [MetricSpace Y] [Space Y]

private theorem both {x y z w : X} {D : ℝ} (a : dist x z ≤ D) (b : dist y w ≤ D) (t : I) :
    dist (chord x y t) (chord z w t) ≤ D :=
  (dist_chord_le ..).trans
    ((add_le_add (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr t.2.2))
        (mul_le_mul_of_nonneg_left b t.2.1)).trans_eq (by ring))

variable [WSpace X] [WSpace Y]
  {f f' : S → X} {g g' : S → Y}
  {G : S → X → Y} {V : Set S} {A : ℝ}
  {Ω : (ι : Type) → [Finite ι] → (ι → Port S) → Prop}

/-! Transfer the gauge control to reference distance, locally and
extended to interpolations. -/

theorem LocalGauge.local_control (c : LocalGauge Ω f f' g g' V G)
    (ht : Tame S) {x : S} (hx : x ∈ V) :
    ∃ U ∈ 𝓝 x, U ⊆ V ∧
      ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧
      ∀ a ∈ V, ∀ t : ℝ, ∀ y ∈ U, ∀ z ∈ U,
        dist (G y (slide f f' t a)) (G z (slide f f' t a)) ≤ C * dist y z ^ α := by
  obtain ⟨p, sub, C, α, pos, hold⟩ := c.control
  obtain ⟨L, U, hu, lip⟩ := ht.tgt p (sub hx)
  have maps : MapsTo p.symm (V ∩ U) (p.source ∩ p ⁻¹' V) :=
    fun y hy => ⟨p.map_target (sub hy.1), mem_preimage.mpr
      (by rw [p.right_inv (sub hy.1)]; exact hy.1)⟩
  refine ⟨_, inter_mem (c.op.mem_nhds hx) hu, inter_subset_left,
    ((C * L ^ (α : ℝ) : ℝ≥0) : ℝ), α, by positivity, NNReal.coe_pos.mpr pos, ?_⟩
  intro a ha t y hy z hz
  have le (v : X) (hv : v ∈ f '' V ∪ f' '' V) :=
    ((hold v hv).comp (lip.mono inter_subset_right).holderOnWith maps).dist_le hy hz
  simp only [Function.comp_apply, p.right_inv (sub hy.1), p.right_inv (sub hz.1), mul_one] at le
  rw [slide, (c.rigid _ hy.1).1.map_chord, (c.rigid _ hz.1).1.map_chord]
  exact both (le _ (.inl ⟨_, ha, rfl⟩)) (le _ (.inr ⟨_, ha, rfl⟩)) _

/-! For continuity even across the sampled disks. -/

theorem LocalGauge.cts (c : LocalGauge Ω f f' g g' V G)
    (ht : Tame S)
    {u : S → X} (hu : Continuous u)
    {a z : S} {t : ℝ} (ha : a ∈ V) (hz : z ∈ V)
    (hm : u z = slide f f' t a) :
    ContinuousAt (fun w => G w (u w)) z := by
  obtain ⟨U, un, sub, C, α, -, pos, h⟩ := c.local_control ht hz
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h' : ContinuousAt (fun w => dist (u w) (u z) + C * dist w z ^ α) z :=
    (hu.continuousAt.dist continuousAt_const).add
      (continuousAt_const.mul ((continuousAt_id.dist continuousAt_const).rpow_const (.inr pos.le)))
  have t' := h'.tendsto
  simp only [dist_self, Real.zero_rpow pos.ne', mul_zero, add_zero] at t'
  refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_ t'
  filter_upwards [un] with w hw
  refine (dist_triangle _ (G w (u z)) _).trans
    (add_le_add ((c.rigid _ (sub hw)).1.dist_eq ..).le ?_)
  rw [hm]
  exact h _ ha _ _ hw _ (mem_of_mem_nhds un)

theorem LocalGauge.slide (c : LocalGauge Ω f f' g g' V G)
    {x : S} (hx : x ∈ V) (t : ℝ) :
    G x (SurfaceEnergy.slide f f' t x) = SurfaceEnergy.slide g g' t x := by
  obtain ⟨iso, -, h, h'⟩ := c.rigid _ hx
  rw [SurfaceEnergy.slide, SurfaceEnergy.slide, iso.map_chord, h, h']

/-! Permit more general samplings: the actual holes can be
somewhat larger than those in the drip estimate. -/

abbrev focusHead : ℝ := Real.log 2

theorem glint_pos : 0 < focusHead := Real.log_pos (by norm_num)

theorem glint_le : focusHead ≤ widening := Real.log_le_log (by norm_num) (by norm_num)

structure Actual (S : Type) [MetricSpace S] [ChartedSpace ℂ S] (A : ℝ)
    extends Drop S A where
  Q : ι → Port S
  legal : Legal Q
  center (i : ι) : (P i).center = (Q i).center
  sub (i : ι) : (P i).disk ⊆ (Q i).disk
  width (i : ι) : Width Q i focusHead
  near (i : ι) {x : S} (hx : x ∈ ((Q i).add focusHead).disk) :
    dist x (Q i).center ≤ halo A h (tiny h)

def Drop.actual (x : Drop S A) : Actual S A :=
  ⟨x, x.P, x.legal, fun _ => rfl, fun _ => Subset.rfl,
    fun i => (x.width i).mono glint_pos glint_le,
    fun i _ hx => x.n.dist_halo i ((x.P i).disk_mono glint_le hx)⟩

def spill (S : Type) [MetricSpace S] [ChartedSpace ℂ S] (A : ℝ) :
    Filter (Actual S A) :=
  comap Actual.toDrop (drip S A)

theorem spilling : Tendsto Actual.toDrop (spill S A) (drip S A) := tendsto_comap

theorem spilling_rings [CompactSpace S] (ht : Tape S) (ha : 0 < A)
    {M : ℝ} (hm : 0 ≤ M) {R : ℝ} (hr : 0 < R) :
    ∀ᶠ a in spill S A, Loaded a.Q ∧
      ∀ {x : S} {Z : Type v} [MetricSpace Z] [WSpace Z] {u v : S → Z},
        let s := closedBall x R
        ContinuousOn u s → ContinuousOn v s →
        WeakHarmonic u (s ∩ ocean a.Q) → WeakHarmonic v (s ∩ ocean a.Q) →
        (∀ y ∈ s, dist (u y) (v y) ≤ M) →
        (∀ i, ∀ y ∈ s, y ∈ (a.Q i).disk → dist (u y) (v y) ≤ a.h ^ 3) →
        dist (u x) (v x) ≤ 2 * a.h ^ 3 := by
  -- variant of dripping_rings
  filter_upwards [spilling.eventually ((dripping.eventually (shield ht ha 1 hm hr 3)).and
    dripping_loaded)] with a ⟨sh, load⟩
  refine ⟨fun x => ?_, fun {x Z} _ _ {u v} cu cv hu hv high low => ?_⟩
  · obtain ⟨i, h⟩ := load x
    exact ⟨i, a.center i ▸ h⟩
  rw [two_mul]
  refine sh _ (tiny_log _).le _ a.P a.n x (pow_nonneg a.n.pos.le _)
    (fun y hy => (cu y hy).dist (cv y hy)) (hu.sh_dist hv) high ?_
    (fun i y hy h => low i y hy (a.sub i h))
  intro y hy off
  obtain ⟨i, hi⟩ := not_forall_not.mp (mt mem_ocean.mpr fun h => off ⟨hy, h⟩)
  exact low i y hy hi

/-! The core estimate: agree locally to high accuracy **also
after freezing the transformation on a small neighborhood**. -/

def WellBounded (f f' : S → X) (D : ℝ) : Prop :=
  0 ≤ D ∧ ∀ x y, dist (f x) (f y) ≤ D ∧ dist (f' x) (f y) ≤ D

variable [IsSurface S] [CompactSpace S]

theorem WellBounded.max {D : ℝ} (h : WellBounded f f' D)
    {d : Actual S A} (l : Loaded d.Q)
    {u : S → X} {t : ℝ} (hu : Filled d.Q (sample d.Q (slide f f' t)) u)
    (x y : S) :
    dist (u x) (f y) ≤ D := by
  refine hu.max d.legal (fun i => ?_) x (l x)
  have h' := h.2 (d.Q i).center y
  have := both h'.1 h'.2 (step t)
  rwa [chord_same] at this

def Rim (d : Actual S A) (f f' : S → X) (g g' : S → Y) (i : d.ι) : Prop :=
  ∃ α : X → Y, Isometry α ∧ WMap α ∧
    α (sample d.Q f i) = sample d.Q g i ∧ α (sample d.Q f' i) = sample d.Q g' i ∧
    ∀ (t : ℝ) (u : S → X), Filled d.Q (sample d.Q (slide f f' t)) u →
      ∀ v : S → Y, Filled d.Q (sample d.Q (slide g g' t)) v →
      ∀ x ∈ ((d.Q i).add focusHead).disk,
        dist (α (u x)) (v x) ≤ 4 * d.h ^ 3

theorem local_rim (c : LocalGauge Ω f f' g g' V G)
    (ht : Tame S) {p : S} (hp : p ∈ V)
    {D E : ℝ} (hf : WellBounded f f' D) (hg : WellBounded g g' E) (ha : 0 < A) :
    ∃ s ∈ 𝓝 p, ∀ᶠ d in spill S A, Ω _ d.Q →
      ∀ i, (d.Q i).center ∈ s → Rim d f f' g g' i := by
  obtain ⟨U, un, sub, C, a, hc, pos, hold⟩ := c.local_control ht hp
  obtain ⟨δ, δp, ball⟩ := nhds_basis_closedBall.mem_iff.mp un
  have r : 0 < δ / 4 := by positivity
  refine ⟨_, closedBall_mem_nhds _ r, ?_⟩
  have pos' := add_nonneg hf.1 hg.1
  filter_upwards [spilling_rings.{v} ht.tape ha (add_nonneg pos' pos') r,
    spilling.eventually (dripping_size ha r),
    spilling.eventually (dripping.eventually (halo_tiny ha hc zero_le_one pos 3))]
    with d ⟨load, rings⟩ small error good i hi
  let o := (d.Q i).center
  change dist o p ≤ δ / 4 at hi
  have oi : o ∈ U := ball (hi.trans (by linarith only [r]))
  obtain ⟨oi1, oi2, oi3, oi4⟩ := c.rigid o (sub oi)
  refine ⟨G o, oi1, oi2, oi3, oi4, ?_⟩
  intro t u hu v hv x hx
  have xo := d.near i hx
  have xp : dist x p ≤ δ / 2 := (dist_triangle _ _ _).trans
    ((add_le_add (xo.trans small) hi).trans (by linarith only))
  let s := closedBall x (δ / 4)
  have s' : closedBall x (δ / 2) ⊆ U :=
    (closedBall_subset_closedBall' (by linarith only [xp])).trans ball
  have su : s ⊆ U := (closedBall_subset_closedBall (by linarith only [r])).trans s'
  have xu := su (mem_closedBall_self r.le)
  have high {z} (hz : z ∈ U) (y : S) : dist (G z (u y)) (v y) ≤ D + E := by
    refine (dist_triangle_right _ _ _).trans (add_le_add ?_ (hg.max load hv y z))
    rw [← (c.rigid _ (sub hz)).2.2.1, (c.rigid _ (sub hz)).1.dist_eq]
    exact hf.max load hu y z
  have close {j} {y} (hj : y ∈ (d.Q j).disk) :=
    d.near j ((d.Q j).disk_subset_add glint_pos.le hj)
  have center {j} {y} (hy : y ∈ s) (hj : y ∈ (d.Q j).disk) :
      (d.Q j).center ∈ U :=
    s' ((dist_triangle_left _ _ y).trans
      ((add_le_add ((close hj).trans small) (mem_closedBall.mp hy)).trans (by linarith only)))
  rw [one_mul] at error
  have low {j} {y} (hy : y ∈ s) (hj : y ∈ (d.Q j).disk)
      {z w} (hz : z ∈ U) (hw : w ∈ U) (h : dist z w ≤ halo A d.h (tiny d.h)) :
      dist (G z (u y)) (G w (u y)) ≤ d.h ^ 3 := by
    rw [hu.eq j hj]
    exact (hold _ (sub (center hy hj)) t _ hz _ hw).trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg h pos.le) hc).trans error)

  -- First shield: freeze the gauge at the hole vs at x.
  have h1 : dist (G o (u x)) (G x (u x)) ≤ 2 * d.h ^ 3 := by
    have rx := c.rigid _ (sub xu)
    refine rings (oi1.continuous.comp hu.continuous).continuousOn
      (rx.1.continuous.comp hu.continuous).continuousOn
      ((hu.weakHarmonic.map oi2).mono inter_subset_right)
      ((hu.weakHarmonic.map rx.2.1).mono inter_subset_right)
      (fun y _ => (dist_triangle_right _ _ _).trans (add_le_add (high oi y) (high xu y)))
      (fun j y hy hj => low hy hj oi xu ?_)
    rw [dist_comm]; exact xo
  -- Second shield: diagonal gauge.
  have h2 : dist (G x (u x)) (v x) ≤ 2 * d.h ^ 3 := by
    have hw := c.tests _ _ d.legal load good u ⟨step t, hu⟩
    refine rings ?_ hv.continuous.continuousOn
      (hw.mono (inter_subset_inter_left _ (su.trans sub)))
      (hv.weakHarmonic.mono inter_subset_right)
      (fun y hy => (high (su hy) y).trans (le_add_of_nonneg_right pos')) ?_
    · intro y hy
      apply ContinuousAt.continuousWithinAt
      by_cases ocean : y ∈ ocean d.Q
      · exact hw.continuousOn.continuousAt
          ((c.op.inter d.legal.isOpen_ocean).mem_nhds ⟨sub (su hy), ocean⟩)
      obtain ⟨j, hj⟩ := not_forall_not.mp (mt mem_ocean.mpr ocean)
      exact c.cts ht hu.continuous (sub (center hy hj)) (sub (su hy)) (hu.eq j hj)
    · intro j y hy hj
      have eq : G (d.Q j).center (u y) = v y := by
        rw [hu.eq j hj, hv.eq j hj]
        exact c.slide (sub (center hy hj)) _
      rw [← eq]
      exact low hy hj (su hy) (center hy hj) (close hj)
  exact (dist_triangle _ _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

theorem rims (h : Notes Ω f f' g g') (ht : Tame S) (ha : 0 < A) :
    ∀ᶠ d in spill S A, Ω _ d.Q →
      ∀ i, Rim d f f' g g' i ∨
        (sample d.Q f i = sample d.Q f' i ∧ sample d.Q g i = sample d.Q g' i) := by
  obtain ⟨K, k, ef, eg, cover⟩ := h.support
  obtain ⟨_, hf⟩ := bound_pair h.hold.1.continuous h.hold.2.1.continuous
  obtain ⟨_, hg⟩ := bound_pair h.hold.2.2.1.continuous h.hold.2.2.2.continuous
  have e : ∀ᶠ d in spill S A, ∀ x ∈ K,
      Ω _ d.Q → ∀ i, (d.Q i).center = x → Rim d f f' g g' i := by
    refine gather k fun p hp => ?_
    obtain ⟨_, _, h, c⟩ := cover p hp
    obtain ⟨s, n, r⟩ := local_rim c ht h hf hg ha
    exact ⟨s, n, r.mono fun _ hr _ hx good i eq => hr good i (eq ▸ hx)⟩
  filter_upwards [e] with d hd good i
  by_cases hi : (d.Q i).center ∈ K
  · exact .inl (hd _ hi good i rfl)
  · exact .inr ⟨ef hi, eg hi⟩

variable [Nonempty X] [Nonempty Y]
  [CompleteSpace X] [DiskSpace X] [PureSpace X]
  [CompleteSpace Y] [DiskSpace Y] [PureSpace Y]
  [Water.{u}] [Water.{v}] [Charge.{u}] [Charge.{v}]

theorem fees_approx (h : Notes Ω f f' g g') (ht : Tame S) (ha : 0 < A) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ d in spill S A, Ω _ d.Q →
      |(fee d.Q (sample d.Q f') - fee d.Q (sample d.Q f)) -
        (fee d.Q (sample d.Q g') - fee d.Q (sample d.Q g))| ≤ d.accent D := by
  obtain ⟨D, hd, le⟩ := bound_pair h.hold.1.continuous h.hold.2.1.continuous
  refine ⟨D * 4, by positivity, ?_⟩
  filter_upwards [rims h ht ha] with d rims good
  refine (Charge.for_fee d.legal X).compare₂ (Charge.for_fee d.legal Y) ?_
  intro t hp
  have w := Water.supply d.legal Y
  obtain ⟨u, hu⟩ : ∃ u, Filled d.Q (slide (sample d.Q f) (sample d.Q f') t) u :=
    ⟨_, (Water.supply d.legal X).solve _⟩
  obtain ⟨v, hv⟩ : ∃ v, Filled d.Q (slide (sample d.Q g) (sample d.Q g') t) v :=
    ⟨_, w.solve _⟩
  refine ⟨_, _, hu, hv, ?_⟩
  let := Fintype.ofFinite d.ι
  rw [tsum_fintype, tsum_fintype, ← Finset.sum_sub_distrib, ← tsum_fintype (L := .unconditional _)]
  apply d.accent_sum
  intro i
  have pos := sub_nonneg.mpr hp.2.le
  have wid := widening_pos
  have ph := d.n.pos
  rcases rims good i with ⟨α, iso, aw, eq, eq', rim⟩ | ⟨ef, eg⟩
  swap
  · rw [slide, ef, chord_same, flux_same, slide, eg, chord_same, flux_same, sub_self, abs_zero]
    positivity
  have wi : WMap (id : Y → Y) :=
    ⟨continuous_id, fun _ _ hw => congrArg wCenter (ContinuousMap.ext hw)⟩
  rw [← eq', ← flux.map iso]
  refine (w.flux_compare (hu.map aw) d.legal hv (d.width i) (d.width i) wi isometry_id ?_
    (fun z => rim _ _ hu _ hv _ ((d.Q i).read_mem _ z)) _).trans ?_
  · rw [Function.comp_apply, slide, slide, iso.map_chord, eq, eq']
    rfl
  · rw [Function.comp_apply, iso.dist_eq, slide, dist_chord_right,
      coe_step (Ico_subset_Icc_self hp), dist_comm]
    have eq (x y : ℝ) :
        2 * Real.pi * (x * (D*4)) * y / widening = 2 * Real.pi * (x * D) * y / focusHead := by
      rw [widening, show (16 : ℝ) = 2^4 by norm_num, Real.log_pow, ← focusHead]
      push_cast
      ring
    rw [eq]
    have := glint_pos
    gcongr
    exact (le _ _).2

theorem score_over (h : Notes Ω f f' g g') (ht : Tame S) (ha : 0 < A)
    (L : Filter (Actual S A)) (sm : L ≤ spill S A)
    (tx : ∀ k : S → X, Hold k →
      Tendsto (fun d => ENNReal.ofReal (fee d.Q (sample d.Q k))) L (𝓝 (cost k)))
    (ty : ∀ k : S → Y, Hold k →
      Tendsto (fun d => ENNReal.ofReal (fee d.Q (sample d.Q k))) L (𝓝 (cost k)))
    (freq : ∃ᶠ d in L, Ω _ d.Q) :
    cost g' + cost f = cost g + cost f' := by
  obtain ⟨D, hd, e⟩ := fees_approx h ht ha
  obtain ⟨hf, hf', hg, hg'⟩ := h.hold
  have s := (ty _ hg').add (tx _ hf)
  have t := (ty _ hg).add (tx _ hf')
  have z := ((accent_small ht.tape ha hd).comp spilling).mono_left sm
  refine le_antisymm
    ((le_of_tendsto_of_tendsto_of_frequently s (t.add z) ?_).trans_eq (add_zero _))
    ((le_of_tendsto_of_tendsto_of_frequently t (s.add z) ?_).trans_eq (add_zero _))
  all_goals
    apply (freq.and_eventually (e.filter_mono sm)).mono
    rintro d ⟨good, le⟩
    have fpos := (Charge.for_fee d.legal X).nonneg
    have gpos := (Charge.for_fee d.legal Y).nonneg
    rw [← ENNReal.ofReal_add (gpos _) (fpos _), ← ENNReal.ofReal_add (gpos _) (fpos _)]
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    linarith only [abs_le.mp (le good)]

variable [ExistenceOfSamples.{u}] [ExistenceOfSamples.{v}]

theorem score_drip (h : Notes Ω f f' g g') (ht : Tame S) (ha : 0 < A)
    (freq : ∃ᶠ b in drip S A, Ω _ b.P) :
    cost g' + cost f = cost g + cost f' := by
  apply score_over h ht ha (map Drop.actual (drip S A))
  · rw [spill, ← map_le_iff_le_comap, map_map]
    exact map_id.le
  · intro k hk
    rw [tendsto_map'_iff]
    exact drip_tendsto ht hk A
  · intro k hk
    rw [tendsto_map'_iff]
    exact drip_tendsto ht hk A
  · rw [frequently_map]
    exact freq

theorem gauge (h : Notes Ω f f' g g') (ht : Tame S)
    (A : ℝ) (freq : ∃ᶠ r in 𝓝[>] (0 : ℝ),
      ∃ (ι : Type) (_ : Finite ι) (P : ι → Port S), Etch A r (tiny r) P ∧ Ω ι P) :
    cost g' + cost f = cost g + cost f' := by
  have ha : 0 < A := by
    obtain ⟨_, _, _, _, n, _⟩ := freq.exists
    exact zero_lt_one.trans_le n.one_le
  apply score_drip h ht (ha.trans_le (loose_ge A))
  rw [drip, frequently_comap]
  apply (freq.and_eventually (tiny_ok A)).mono
  rintro r ⟨⟨ι, fin, P, n, good⟩, small⟩
  exact ⟨⟨r, ι, fin, P, stipple_of_either small (.inl n)⟩, rfl, good⟩

theorem crew_gauge [Spray.{u}] (ht : Tame S)
    {H : Subgroup (S ≃ₜ S)} (crew : Crew H)
    (h : Notes (fun _ _ P => ∀ k ∈ H, Invariant P k) f f' g g') :
    cost g' + cost f = cost g + cost f' := by
  obtain ⟨A, e⟩ := Spray.array.{u} ht crew _ finite_empty
  apply FieldRecovery.gauge h ht A
  apply e.frequently.mono
  rintro r ⟨ι, fin, P, n, -, inv, -⟩
  exact ⟨ι, fin, P, n, inv⟩

theorem Score.of_prerequisites [Stock] [Spray.{u}] : Score.{u,v} := by
  constructor
  · intro T _ _ _ _ X _ _ _ _ _ _ _ Y _ _ _ _ _ _ _ f f' g g' Ω h ht A freq
    exact FieldRecovery.gauge (Ω := Ω) (f := f) (f' := f') (g := g) (g' := g') h ht A freq
  intro T _ _ _ _ X _ _ _ _ _ _ _ Y _ _ _ _ _ _ _ f f' g g' H crew h
  let := reference T
  exact FieldRecovery.crew_gauge (f := f) (f' := f') (g := g) (g' := g') (tame T) crew h

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery

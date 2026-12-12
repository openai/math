module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SampleConvergence

/-!
# Temperate costs (*Arithmetic estimates* §§C.7,C.9)

Closed disk and filled-solution comparison; convexity;
submean inequality.

Key trick for the upper bound on the cost of a filled solution:
compare a sample with a **much** finer sample allowed to delete
around the original fixed disks. Our gate proof allows this,
because the map is constant on each of these disks. Survivors
can be inserted alongside the original holes at negligible expense,
so their fee is at most the original fee plus a negligible amount.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

universe u

section
variable {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
  {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
  {ι : Type} [Finite ι] {P : ι → Port S}

section Convexity

variable [ExistenceOfSamples.{u}]

/-- Upper tests. -/
theorem drip_le (ht : Tape S) {f : S → X} (hf : Continuous f) {A : ℝ}
    {b : Drop S A → ℝ≥0∞} {B : ℝ≥0∞} (hb : Tendsto b (drip S A) (𝓝 B))
    (le : ∃ᶠ d in drip S A, ENNReal.ofReal (fee d.P (sample d.P f)) ≤ b d) :
    cost f ≤ B := by
  by_contra! q
  obtain ⟨r, br, rf⟩ := exists_between q
  obtain ⟨δ, p, lo⟩ := (ExistenceOfSamples.sampling ht).lower hf rf A 1
  obtain ⟨d, ⟨hd, bd⟩, hh⟩ := ((le.and_eventually (hb.eventually (gt_mem_nhds br))).and_eventually
    (dripping.eventually (fine_small.eventually (gt_mem_nhds p)))).exists
  exact (lo d.h _ hh (tiny_log _).le d.ι d.fin d.P (.inr d.n) (sample d.P f)
    (fun i => by rw [dist_self]; exact p.le)).not_ge (hd.trans bd.le)

variable [Charge.{u}]

theorem cost_convex (ht : Tame S) {f g : S → X} (hf : Hold f) (hg : Hold g) (t : I) :
    cost (fun x => chord (f x) (g x) t) ≤
      ENNReal.ofReal (1 - t) * cost f + ENNReal.ofReal t * cost g := by
  obtain ⟨A, _, h⟩ := drips ht.tape
  have c := hf.continuous
  have d := hg.continuous
  refine drip_le ht.tape (by fun_prop)
    ((ENNReal.Tendsto.const_mul (drip_tendsto ht hf A) (Or.inr ENNReal.ofReal_ne_top)).add
    (ENNReal.Tendsto.const_mul (drip_tendsto ht hg A) (Or.inr ENNReal.ofReal_ne_top)))
    (Eventually.frequently (Eventually.of_forall fun s => ?_))
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr t.2.2), ← ENNReal.ofReal_mul t.2.1]
  exact (ENNReal.ofReal_le_ofReal
    ((Charge.for_fee s.legal X).convex (sample s.P f) (sample s.P g) t)).trans ENNReal.ofReal_add_le

theorem cost_mean (ht : Tame S) (F : S → C(Circle, X)) (hf : Hold F) :
    cost (fun x => wCenter (F x)) ≤ ∫⁻ z, cost (fun x => F x z) ∂OAI.Analysis.Harmonic.circleMeasure := by
  obtain ⟨C, α, p, hp⟩ := ht.hold_iff.mp hf
  obtain ⟨A, ha, h⟩ := drips ht.tape
  apply ENNReal.le_of_forall_pos_le_add
  intro ε e _
  refine drip_le ht.tape (continuous_wCenter.comp hf.continuous)
    (A := A) tendsto_const_nhds (Eventually.frequently ?_)
  filter_upwards [dripping.eventually (penalty_tiny (X := X) ht.tape ha C p
    (NNReal.coe_pos.mpr e))] with d err
  let w := fun z => fee d.P (sample d.P (fun x => F x z))
  have prices := Charge.for_fee d.legal X
  have cw : Continuous w := prices.continuous.comp (continuous_pi fun _ => (F _).continuous)
  have le : fee d.P (sample d.P (fun x => wCenter (F x))) ≤ ∫ z, w z ∂OAI.Analysis.Harmonic.circleMeasure :=
    (PureSpace.rates d.legal).average (fun i => F (d.P i).center)
  refine (ENNReal.ofReal_le_ofReal le).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal (loop_integrable cw)
    (Eventually.of_forall fun _ => prices.nonneg _)]
  have point (z : Circle) : ENNReal.ofReal (w z) ≤ cost (fun x => F x z) + (ε : ℝ≥0∞) := by
    have hz : HolderWith C α (fun x => F x z) := by
      intro x y
      refine le_trans ?_ (hp x y)
      rw [edist_dist, edist_dist]
      exact ENNReal.ofReal_le_ofReal (ContinuousMap.dist_apply_le_dist z)
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (sample_le d.n.legal _).trans (add_le_add le_rfl
      (ENNReal.ofReal_le_ofReal (err d.n hz).le))
  refine (lintegral_mono point).trans_eq ?_
  rw [lintegral_add_right _ measurable_const]
  simp

end Convexity

omit [CompleteSpace X] [DiskSpace X] in
theorem cost_const (a : X) : cost (fun _ : S => a) = 0 := by
  rw [← nonpos_iff_eq_zero]
  refine iSup_le (fun i => iSup_le fun fin => iSup_le fun Q => iSup_le fun h => ?_)
  rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero, sub_nonpos]
  exact le_trans ((PureSpace.rates (h.puff_base widening_pos.le)).const a).le
    (penalty_nonneg Q _)

variable [ExistenceOfSamples.{u}] [Water.{u}] [FluxComparison.{u}]

theorem coarse_bound (ht : Tame S)
    {w : ℝ} (hw : 0 < w) (hp : Legal (puff P w))
    {f : S → X} (hf : Hold f) (a : ι → X) (M : ι → ℝ)
    (ha : ∀ i, ∀ x ∈ ((P i).add w).disk, dist (f x) (a i) ≤ M i) :
    ENNReal.ofReal (fee P a) ≤ cost f + ENNReal.ofReal (toll w M) := by
  rw [← tsub_le_iff_right, ← ENNReal.ofReal_sub _ (toll_nonneg hw.le M)]
  refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
  obtain ⟨A, _, h⟩ := drips ht.tape
  obtain ⟨δ, p, win⟩ := gate hf.continuous hw hp
    (fun i x hx => (dist_comm (a i) (f x)).trans_le (ha i x hx)) ht.tape A 1
    ((ENNReal.lt_ofReal_iff_toReal_lt (ne_top_of_lt hr)).mp hr)
  refine ge_of_tendsto (drip_tendsto ht hf A) ?_
  filter_upwards [dripping.eventually win] with d wd
  exact ((ENNReal.lt_ofReal_iff_toReal_lt (ne_top_of_lt hr)).mpr
    (wd _ (tiny_log _).le d.ι d.P (.inr d.n) _ (fun _ => by rw [dist_self]; exact p.le))).le

theorem fixed_disk [Charge.{u}] (ht : Tame S)
    (hp : Legal P)
    {f : S → X} (hf : Hold f) (a : ι → X) (ha : ∀ i, EqOn f (fun _ => a i) (P i).disk) :
    ENNReal.ofReal (fee P a) ≤ cost f := by
  have t : Tendsto (fun w => fee (puff P (-w)) a) fine (𝓝 (fee P a)) := by
    have p : Tendsto (fun w => fun _ : ι => -w) fine (𝓝 0) := by
      refine tendsto_pi_nhds.mpr fun i => ?_
      simpa using fine_small.neg
    simpa only [widen_zero] using! (Charge.for_fee hp X).levels a |>.tendsto.comp p
  refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp t) ?_
  filter_upwards [fine_pos] with w hw
  have low (i : ι) (x : S) (hx : x ∈ ((puff P (-w) i).add w).disk) :
      dist (f x) (a i) ≤ 0 := by
    have h : x ∈ (P i).disk := by simpa [puff, Port.add_add] using hx
    simp [ha i h]
  simpa [toll] using coarse_bound ht hw
    (P := puff P (-w)) (by simpa [puff_puff]) hf a (fun _ => 0) low

end

section
variable {S : Type} [MetricSpace S] [ChartedSpace ℂ S]
  {ι κ : Type} [Finite ι] [Finite κ] {P : ι → Port S} {Q : κ → Port S}
  {X : Type u} [MetricSpace X] {f : S → X} {a : ι → X}

section Mask

/-- Color-code test holes: snap their color to an old datum if close enough.
This groups holes that meet a common old disk. -/
theorem mask_filled
    (hp : Legal P) (hq : Legal (puff Q widening))
    (old : ∀ i, EqOn f (fun _ => a i) (P i).disk)
    {r : ℝ} (rp : 0 ≤ r)
    (new : ∀ j, ∀ x ∈ ((Q j).add widening).disk, dist (sample Q f j) (f x) ≤ r)
    (apart : ∀ i i', dist (a i) (a i') ≤ r + r → a i = a i') :
    ∃ L, (∀ i, (P i).disk ⊆ L) ∧ Mask Q widening L (sample Q f) f (fun _ => 3 * r) := by
  let b := sample Q f
  have snap (j : κ) : ∃ z : X, dist (b j) z ≤ r ∧ ∀ i, dist (b j) (a i) ≤ r → z = a i := by
    by_cases h : ∃ i, dist (b j) (a i) ≤ r
    · obtain ⟨i, hi⟩ := h
      exact ⟨_, hi, fun k hk => apart i k ((dist_triangle_left ..).trans (add_le_add hi hk))⟩
    exact ⟨b j, by simpa, fun i hi => (h ⟨i, hi⟩).elim⟩
  choose z near eq using snap
  let key := Sum.elim a z
  let piece (i : ι ⊕ κ) := (Sum.elim P (puff Q widening) i).disk
  have overlap (x : S) : ∀ i k, x ∈ piece i → x ∈ piece k → key i = key k := by
    have cross (i : ι) (j : κ) (hi : x ∈ (P i).disk) (hj : x ∈ ((Q j).add widening).disk) :
        z j = a i := eq j i (by simpa [old i hi] using new j x hj)
    rintro (i|i) (k|k) hi hk
    · exact (old i hi).symm.trans (old k hk)
    · exact (cross i k hi hk).symm
    · exact cross k i hk hi
    · have e : i = k := not_not.mp fun h => disjoint_left.mp (hq.disjoint h) hi hk
      rw [e]
  let color := rangeFactorization key
  let patch (t : range key) := ⋃ i : {i // color i = t}, piece i
  have contains (i) : piece i ⊆ patch (color i) :=
    subset_iUnion (fun k : {k // color k = color i} => piece k) ⟨i, rfl⟩
  have := (finite_range key).to_subtype
  refine ⟨⋃ t, patch t, fun i => (contains (.inl i)).trans (subset_iUnion _ _),
    mask_blocks patch (fun j => color (.inr j)) ?_ ?_ (fun j => contains (.inr j)) ?_ ?_⟩
  · have cl : ∀ i, IsClosed (piece i) := by
      rintro (i|j)
      · exact (hp.sound i).closed
      · exact (hq.sound j).closed
    exact fun _ => isClosed_iUnion_of_finite fun _ => cl _
  · intro s t st
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨⟨i, rfl⟩, hi⟩ := mem_iUnion.mp hx
    obtain ⟨⟨k, rfl⟩, hk⟩ := mem_iUnion.mp hy
    exact st (Subtype.ext (overlap x i k hi hk))
  · intro j x hx
    obtain ⟨⟨i, e⟩, hi⟩ := mem_iUnion.mp hx
    have bound : dist (key i) (f x) ≤ r + r := by
      cases i with
      | inl i => rw [old i hi]; change dist (a i) _ ≤ _; rw [dist_self]; positivity
      | inr i =>
        exact (dist_triangle_left ..).trans (add_le_add (near i) (new i x hi))
    rw [show key i = z j from congrArg Subtype.val e] at bound
    exact (dist_triangle _ _ _).trans ((add_le_add (near j) bound).trans_eq (by ring))
  · intro i j e
    have d := near j
    rw [← show z i = z j from congrArg Subtype.val e] at d
    exact (dist_triangle_right ..).trans ((add_le_add (near i) d).trans (by linarith only [rp]))

end Mask

section Survive
variable [IsSurface S] [CompactSpace S] [WSpace X] [Space X]
  [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X] [FluxComparison.{u}]

/-- When the sample holes avoid the old ones even after enlargement,
there's an easy comparison by insertion. -/
theorem survive
    (hp : Legal P) (hu : Filled P a f)
    (hq : Legal (puff Q widening))
    (dis : ∀ j i, Disjoint ((Q j).add widening).disk (P i).disk)
    {r : ℝ} (rp : 0 ≤ r)
    (new : ∀ j, ∀ x ∈ ((Q j).add widening).disk, dist (sample Q f j) (f x) ≤ r) :
    fee Q (sample Q f) ≤ fee P a + toll widening (fun _ : κ => 3 * r) := by
  refine insert_test widening_pos hq hp dis fun s hs legal => ?_
  let R := Sum.elim (puff Q s) P
  obtain ⟨u, h⟩ := (PureSpace.rates legal).solve (Sum.elim (sample Q f) a)
  have sub : ocean R ⊆ ocean P :=
    fun _ hx => mem_ocean.mpr fun i => mem_ocean.mp hx (.inr i)
  have sh := (hu.weakHarmonic.mono sub).sh_dist h.weakHarmonic
  have le : ∀ x ∈ bay R, dist (f x) (u x) ≤ r := by
    refine sh.le_ocean legal (hu.continuous.dist h.continuous) ?_
    intro i x hx
    rw [h.eq i hx]
    cases i with
    | inl j =>
      rw [dist_comm]
      exact new j x ((Q j).disk_mono (hs.trans widening_pos.le) hx)
    | inr i =>
      rw [hu.eq i hx]
      simpa
  refine ⟨u, h, fun j x hx => ?_⟩
  have hb : x ∈ bay R := (bay_clopen _).connectedComponent_subset
    (mem_bay_center R (.inl j)) ((hq.sound j).component hx)
  exact (dist_triangle _ _ _).trans
    ((add_le_add (new j x hx) (le x hb)).trans (by linarith only [rp]))

end Survive

section Drop

variable {A : ℝ}

theorem drop_toll (ht : Tape S) (ha : 0 < A) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d in drip S A, ∀ (κ : Type) [Finite κ], Nat.card κ ≤ Nat.card d.ι →
      toll widening (fun _ : κ => 3 * d.h ^ 3) < ε := by
  have c := div_nonneg Real.pi_pos.le widening_pos.le
  filter_upwards [dripping.eventually (dust ht ha
      (mul_nonneg c (by norm_num : (0 : ℝ) ≤ 9)) he),
    dripping.eventually (fine_small.eventually (ge_mem_nhds zero_lt_one))]
      with d err h κ fin card
  refine lt_of_le_of_lt ?_ (err d.n.toNet)
  rw [mul_assoc, mul_left_comm 9]
  refine mul_le_mul_of_nonneg_left ((sum_le_card (fun i => ?_)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) ?_)) c
  · rw [mul_pow, sq (d.h ^ 3)]
    exact mul_le_mul (by norm_num) (mul_le_of_le_one_right (pow_nonneg d.n.pos.le _)
      (pow_le_one₀ d.n.pos.le h)) (mul_self_nonneg _) (by norm_num)
  · exact mul_nonneg (by norm_num) (pow_nonneg d.n.pos.le _)

variable [IsSurface S] [CompactSpace S]

theorem drop_osc (ht : Tame S) (hf : Hold f) (ha : 0 < A) (n : ℕ) :
    ∀ᶠ d in drip S A, ∀ i, ∀ x ∈ ((d.P i).add widening).disk,
      dist (sample d.P f i) (f x) ≤ d.h ^ n := by
  obtain ⟨C, α, p, h⟩ := ht.hold_iff.mp hf
  filter_upwards [dripping.eventually (halo_tiny ha C.coe_nonneg zero_le_one
    (NNReal.coe_pos.mpr p) n)] with d err i x hx
  rw [one_mul] at err
  rw [dist_comm]
  exact (h.dist_le_of_le (d.n.dist_halo i hx)).trans err

end Drop

variable [IsSurface S] [CompactSpace S] [WSpace X] [Space X]
  [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
  [ExistenceOfSamples.{u}] [Water.{u}] [Charge.{u}] [FluxComparison.{u}]

theorem filled (ht : Tame S) (hp : Legal P) (hu : Filled P a f) :
    cost f = ENNReal.ofReal (fee P a) := by
  have hf := ((Water.supply hp X).lip hu).hold
  refine le_antisymm ?_ (fixed_disk ht hp hf a hu.eq)
  apply ENNReal.le_of_forall_pos_le_add
  intro ε e _
  have e3 : 0 < (ε : ℝ) / 3 := div_pos (NNReal.coe_pos.mpr e) (by norm_num)
  obtain ⟨A, ha, nb⟩ := drips ht.tape
  refine le_of_tendsto (drip_tendsto ht hf A) ?_
  -- Coarse sample. The eventual separation condition is only on the
  -- *fixed data* on the original disks.
  have apart : ∀ᶠ h in fine, ∀ i j, dist (a i) (a j) ≤ h^3 + h^3 → a i = a j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    obtain eq | ne := eq_or_ne (a i) (a j)
    · exact Eventually.of_forall fun _ _ => eq
    have t := (fine_small.pow 3).add (fine_small.pow 3)
    rw [zero_pow (by decide : 3 ≠ 0), add_zero] at t
    filter_upwards [t.eventually (gt_mem_nhds (dist_pos.mpr ne))] with h ih low
    exact (ih.not_ge low).elim
  have osc := drop_osc ht hf ha 3
  have tolls := drop_toll ht.tape ha e3
  filter_upwards [osc, dripping.eventually apart, tolls] with d low gap t
  obtain ⟨L, masks, m⟩ := mask_filled hp d.n.legal hu.eq (pow_nonneg d.n.pos.le _) low gap
  obtain ⟨δ, p, g⟩ := m.gate hu.continuous widening_pos d.n.legal ht.tape ha 1 e3
  -- Finer sample. Detects coarse fee even after throwing away around L.
  obtain ⟨b, ⟨low', t'⟩, win⟩ := ((osc.and tolls).and (dripping.eventually g)).exists
  let K := keep b.P L
  let R := K.domRestrict b.P
  have g' : fee d.P (sample d.P f) <
      fee R (sample R f) + toll widening (fun _ : d.ι => 3 * d.h ^ 3) + ε / 3 :=
    win _ (tiny_log _).le b.ι b.P b.n (sample b.P f)
      (fun _ => by rw [dist_self]; exact p.le)
  have l : Legal (puff R widening) := b.n.legal.comp Subtype.val_injective
  have dis (j : K) (i : ι) : Disjoint ((R j).add widening).disk (P i).disk :=
    (show Disjoint L _ from j.2).symm.mono_right (masks i)
  have s := survive hp hu l dis (pow_nonneg b.n.pos.le _) (fun j => low' j)
  rw [← ENNReal.ofReal_coe_nnreal]
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  linarith only [g', s, t d.ι le_rfl,
    t' K (Nat.card_le_card_of_injective _ Subtype.val_injective)]

theorem temper (ht : Tame S) : CostBounds S X where
  fee_le hp _ hf a ha := fixed_disk ht hp hf a ha
  bound hw hp _ hf a M ha := coarse_bound ht hw hp hf a M ha
  filled hp _ _ hu := filled ht hp hu
  const := cost_const
  convex := cost_convex ht
  mean := cost_mean ht

end

/-- Availability of tame reference metrics on compact surfaces. -/
class Stock : Prop where
  offer (S : Type) [t : TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S] :
    ∃ (m : MetricSpace S) (e : t = m.toUniformSpace.toTopologicalSpace),
      @Tame S (m.replaceTopology e) _

section

variable [Stock] (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]

@[implicit_reducible] def reference : MetricSpace S :=
  (Stock.offer S).choose.replaceTopology (Stock.offer S).choose_spec.choose

theorem tame : @Tame S (reference S) _ :=
  (Stock.offer S).choose_spec.choose_spec

end

theorem SurfaceCosts.of_prerequisites [ExistenceOfSamples.{u}] [Water.{u}] [Charge.{u}] [FluxComparison.{u}] [Stock] :
    SurfaceCosts.{u} where
  temper := by
    intro S _ _ _ _ X _ _ _ _ _ _ _
    let := reference S
    exact FieldRecovery.temper (tame S)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery

module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.HoleInsertion

/-!
# Sampling lemma (*Arithmetic estimates* §C.7)

The lower lemma follows directly from the gate inequality. For upper
bounds it suffices that the penalty is small.

Also, a filter convenience for passing to sampling limits: `drip`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

universe u

section Envelope
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {X : Type u} [MetricSpace X]
  {ι : Type} {P : ι → Port S}

omit [ChartedSpace ℂ S] in
theorem osc_shift [CompactSpace S]
    {Y : Type*} [MetricSpace Y] (s : Set S)
    (f : S → X) (g : S → Y) (hg : Continuous g)
    {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x y, dist (f x) (f y) ≤ dist (g x) (g y) + M) :
    diam (f '' s) ≤ diam (g '' s) + M := by
  refine diam_le_of_forall_dist_le (add_nonneg diam_nonneg hM) ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (h x y).trans (add_le_add (dist_le_diam_of_mem
    ((isCompact_range hg).isBounded.subset (image_subset_range _ _))
    (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)) le_rfl)

omit [ChartedSpace ℂ S] in
theorem continuous_osc [CompactSpace S] (s : Set S) :
    Continuous fun f : C(S, X) => diam (f '' s) := by
  have h (f g : C(S, X)) : diam (f '' s) ≤ diam (g '' s) + 2 * dist f g := by
    refine osc_shift _ _ _ g.continuous (by positivity) fun x y => ?_
    have d (z : S) : dist (f z) (g z) ≤ dist f g := ContinuousMap.dist_apply_le_dist z
    linarith only [dist_triangle (f x) (g x) (f y),
      dist_triangle_right (g x) (f y) (g y), d x, d y]
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun f g => ?_).continuous
  rw [Real.dist_eq, NNReal.coe_ofNat]
  exact abs_le.mpr (by constructor <;> linarith only [h f g, h g f, dist_comm f g])

theorem continuous_penalty [CompactSpace S] [Finite ι] (P : ι → Port S) :
    Continuous fun f : C(S, X) => penalty P f := by
  let := Fintype.ofFinite ι
  unfold penalty
  simp only [tsum_fintype]
  exact continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_osc _).pow 2)

theorem penalty_nonneg (P : ι → Port S) (f : S → X) :
    0 ≤ penalty P f :=
  mul_nonneg surcharge_pos.le (tsum_nonneg fun _ => sq_nonneg _)

variable [WSpace X] [Space X]

theorem envelope [Finite ι] (hp : Legal (puff P widening)) (f : S → X) :
    ENNReal.ofReal (fee P (sample P f) - penalty P f) ≤ cost f :=
  le_iSup_of_le ι (le_iSup_of_le ‹Finite ι› (le_iSup_of_le P (le_iSup_of_le hp le_rfl)))

theorem sample_le [Finite ι] (hp : Legal (puff P widening)) (f : S → X) :
    ENNReal.ofReal (fee P (sample P f)) ≤ cost f + ENNReal.ofReal (penalty P f) :=
  tsub_le_iff_right.mp (by rw [← ENNReal.ofReal_sub _ (penalty_nonneg ..)]; exact envelope hp f)

theorem envelope_test {f : S → X} {r : ℝ≥0∞} (hr : r < cost f) :
    ∃ (ι : Type) (_ : Finite ι) (P : ι → Port S), Legal (puff P widening) ∧
      r.toReal < fee P (sample P f) - penalty P f := by
  simp only [cost, lt_iSup_iff, ENNReal.lt_ofReal_iff_toReal_lt (ne_top_of_lt hr)] at hr
  simpa using hr

variable [IsSurface S] [CompactSpace S]
  [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]

theorem lsc [Charge.{u}] :
    LowerSemicontinuous fun f : C(S, X) => cost f := by
  refine lowerSemicontinuous_iSup (fun ι => lowerSemicontinuous_iSup fun fin =>
    lowerSemicontinuous_iSup fun P => lowerSemicontinuous_iSup fun hp => ?_)
  have c := (Charge.for_fee (hp.puff_base widening_pos.le) X).continuous
  have samp : Continuous fun f : C(S, X) => sample P f :=
    continuous_pi fun _ => continuous_eval_const _
  exact (ENNReal.continuous_ofReal.comp ((c.comp samp).sub (continuous_penalty P))).lowerSemicontinuous

end Envelope

section Lower

variable {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
  {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
  [Water.{u}] [FluxComparison.{u}]

theorem lower (ht : Tape S)
    {f : S → X} (hf : Continuous f) {r : ℝ≥0∞} (hr : r < cost f) (A B : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (h c : ℝ), h < δ → |Real.log c| ≤ B / √h →
      ∀ (ι : Type) (_ : Finite ι) (P : ι → Port S), Etch A h c P ∨ BufferedNet A h c P →
      ∀ a : ι → X, (∀ i, dist (a i) (sample P f i) ≤ δ) →
      r < ENNReal.ofReal (fee P a) := by
  obtain ⟨κ, fin, Q, hp, test⟩ := envelope_test hr
  let M (j : κ) := diam (f '' ((Q j).add widening).disk)
  let w := Real.log 2
  have hw : 0 < w := Real.log_pos (by norm_num)
  have ww : w ≤ widening := Real.log_le_log (by norm_num) (by norm_num)
  have low (j : κ) (x : S) (hx : x ∈ ((Q j).add w).disk) :
      dist (sample Q f j) (f x) ≤ M j :=
    dist_le_diam_of_mem
      ((isCompact_range hf).isBounded.subset (image_subset_range _ _))
      (mem_image_of_mem _ (((Q j).add widening).center_mem_disk))
      (mem_image_of_mem _ ((Q j).disk_mono ww hx))
  obtain ⟨δ, d, g⟩ := gate hf hw (hp.puff_mono ww) low ht A B test
  obtain ⟨η, e, ge⟩ := (nhdsGT_basis _).eventually_iff.mp g
  refine ⟨min δ η, lt_min d e, fun h c hh hc ι finite P n a ha => ?_⟩
  rw [ENNReal.lt_ofReal_iff_toReal_lt (ne_top_of_lt hr)]
  exact ge ⟨n.elim (·.pos) (·.pos), (lt_min_iff.mp hh).2⟩ c hc _ P n a
    (fun i => (ha i).trans (min_le_left ..))

end Lower

section Upper

variable {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
  {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
  [Water.{u}] [FluxComparison.{u}]
  {f : S → X}

theorem window (ht : Tape S) (hf : Continuous f)
    (A : ℝ) {W : Set ℝ≥0∞} (hW : W ∈ 𝓝 (cost f)) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ h in fine, ∀ (c : ℝ), |Real.log c| ≤ 1 / √h →
      ∀ (ι : Type) [Finite ι] (P : ι → Port S),
        Etch A h c P ∨ BufferedNet A h c P →
        penalty P f < ε →
        ENNReal.ofReal (fee P (sample P f)) ∈ W := by
  obtain ⟨l, r, base, N, sub⟩ := exists_Icc_mem_subset_of_mem_nhds hW
  have t := (ENNReal.continuous_ofReal.tendsto 0).comp fine_small |>.const_add (cost f)
  rw [ENNReal.ofReal_zero, add_zero] at t
  obtain ⟨ε, e, -, E⟩ := (fine_pos.and (t.eventually N)).exists
  have ev : ∀ᶠ h in fine, ∀ (c : ℝ), |Real.log c| ≤ 1 / √h →
      ∀ (ι : Type) [Finite ι] (P : ι → Port S),
        Etch A h c P ∨ BufferedNet A h c P →
        l ≤ ENNReal.ofReal (fee P (sample P f)) := by
    obtain h | h := le_or_gt l 0
    · exact Eventually.of_forall fun _ _ _ _ _ _ _ => h.trans bot_le
    have := nhdsLT_neBot_of_exists_lt ⟨_, h.trans_le base.1⟩
    obtain ⟨y, hy, mem⟩ := ((frequently_lt_nhds (cost f)).and_eventually N).exists
    obtain ⟨δ, d, lo⟩ := lower ht hf (mem.1.trans_lt hy) A 1
    filter_upwards [fine_small.eventually (gt_mem_nhds d)] with h hh c hc ι fin P n
    exact (lo h c hh hc ι fin P n _ (fun i => by rw [dist_self]; exact d.le)).le
  refine ⟨ε, e, ?_⟩
  filter_upwards [ev] with h lo c hc ι fin P n err
  exact sub ⟨lo c hc ι P n,
    ((sample_le (etch_shrink n).1.legal f).trans
      (add_le_add le_rfl (ENNReal.ofReal_le_ofReal err.le))).trans E⟩

theorem limit (ht : Tape S) {C α : ℝ≥0} (hα : 0 < α) (hf : HolderWith C α f)
    (A : ℝ) {W : Set ℝ≥0∞} (hW : W ∈ 𝓝 (cost f)) :
    ∀ᶠ h in fine, ∀ (ι : Type) (_ : Finite ι) (P : ι → Port S),
      Etch A h (tiny h) P ∨ BufferedNet A h (tiny h) P →
        ENNReal.ofReal (fee P (sample P f)) ∈ W := by
  obtain ⟨ε, e, win⟩ := window ht (hf.continuous hα) A hW
  filter_upwards [win, tiny_ok A, penalty_tiny (X := X) ht
    (A := max (loose A) 1) (zero_lt_one.trans_le (le_max_right ..)) C hα e]
    with h w ok err ι fin P n
  exact w _ (tiny_log h).le ι P n
    (err ((stipple_of_either ok n).weaken (le_max_left ..)) hf)

theorem iter (ht : Tape S) {C : ℝ≥0} (hf : LipschitzWith C f)
    (A : ℝ) {W : Set ℝ≥0∞} (hW : W ∈ 𝓝 (cost f)) :
    ∀ᶠ c in fine, ∀ᶠ h in fine, ∀ (ι : Type) (_ : Finite ι) (P : ι → Port S),
      Etch A h c P ∨ BufferedNet A h c P →
        ENNReal.ofReal (fee P (sample P f)) ∈ W := by
  obtain ⟨ε, e, win⟩ := window ht hf.continuous A hW
  have t := fine_small.const_mul (16*A)
  rw [mul_zero] at t
  filter_upwards [t.eventually (ge_mem_nhds zero_lt_one), penalty_iter (X := X) ht
    (A := max (loose A) 1) (zero_lt_one.trans_le (le_max_right ..)) C e] with c ok err
  filter_upwards [win, err,
    (tendsto_inv_nhdsGT_zero.comp fine_sqrt).eventually (eventually_ge_atTop |Real.log c|)]
    with h w eh hc ι fin P n
  exact w _ (by rw [one_div]; exact hc) ι P n
    (eh ((stipple_of_either ok n).weaken (le_max_left ..)) hf)

theorem sampling (ht : Tape S) : Sampling S X where
  lower hf _ hr := lower ht hf hr
  limit hp _ hf A _ := limit ht hp hf A
  iter hf A _ := iter ht hf A
  formula hf A J hJ := by
    rename_i C f
    have ev {W} (hW : W ∈ 𝓝 (cost f)) : ∀ᶠ c in fine,
        liminf (J · c) fine ∈ W ∧ limsup (J · c) fine ∈ W := by
      obtain ⟨l, r, -, N, sub⟩ := exists_Icc_mem_subset_of_mem_nhds hW
      filter_upwards [iter ht hf A N, hJ] with c win j
      have e : ∀ᶠ h in fine, J h c ∈ Icc l r := by
        filter_upwards [win, j] with h w ⟨ι, fin, P, n, he⟩
        rw [he]; exact w ι fin P (.inl n)
      have low := le_liminf_of_le (h := e.mono fun h eh => eh.1)
      have high := limsup_le_of_le (h := e.mono fun h eh => eh.2)
      have lr : liminf (J · c) fine ≤ limsup (J · c) fine := liminf_le_limsup
      exact ⟨sub ⟨low, lr.trans high⟩, sub ⟨low.trans lr, high⟩⟩
    exact ⟨fun _ w => (ev w).mono (fun _ => And.left),
      fun _ w => (ev w).mono (fun _ => And.right)⟩

end Upper

theorem ExistenceOfSamples.of_prerequisites [Water.{u}] [Charge.{u}] [FluxComparison.{u}] : ExistenceOfSamples.{u} where
  exists_etch ht := FieldRecovery.exists_etch ht
  sampling ht := FieldRecovery.sampling ht
  lsc := FieldRecovery.lsc

/-! ## A sampling filter -/

structure Drop (S : Type) [MetricSpace S] [ChartedSpace ℂ S] (A : ℝ) where
  h : ℝ
  ι : Type
  fin : Finite ι
  P : ι → Port S
  n : BufferedNet A h (tiny h) P

attribute [instance] Drop.fin

def drip (S : Type) [MetricSpace S] [ChartedSpace ℂ S] (A : ℝ) :
    Filter (Drop S A) := comap Drop.h fine

section

variable {S : Type} [MetricSpace S] [ChartedSpace ℂ S] {A : ℝ}

theorem Drop.legal (d : Drop S A) : Legal d.P := d.n.ports

theorem dripping : Tendsto Drop.h (drip S A) fine := tendsto_comap

theorem drips [CompactSpace S] (ht : Tape S) : ∃ A : ℝ, 0 < A ∧ (drip S A).NeBot := by
  obtain ⟨A, ha, he⟩ := fine_stipple ht
  have h : ∃ᶠ _ in drip S A, True :=
    frequently_comap.mpr (he.frequently.mono (by
      rintro h ⟨ι, fin, P, n⟩
      exact ⟨⟨h, ι, fin, P, n⟩, rfl, trivial⟩))
  exact ⟨A, zero_lt_one.trans_le ha, (frequently_iff_neBot.mp h).mono inf_le_left⟩

variable [IsSurface S] [CompactSpace S]
  {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X] [ExistenceOfSamples.{u}]
  {f : S → X}

theorem drip_tendsto_holder (ht : Tape S)
    {C α : ℝ≥0} (hp : 0 < α) (hf : HolderWith C α f) (A : ℝ) :
    Tendsto (fun d => ENNReal.ofReal (fee d.P (sample d.P f))) (drip S A)
      (𝓝 (cost f)) := by
  intro W hW
  have t := (ExistenceOfSamples.sampling ht).limit hp hf A W hW
  exact (dripping.eventually t).mono fun d h => h _ d.fin d.P (.inr d.n)

theorem drip_tendsto (ht : Tame S) (hf : Hold f) (A : ℝ) :
    Tendsto (fun d => ENNReal.ofReal (fee d.P (sample d.P f))) (drip S A)
      (𝓝 (cost f)) := by
  obtain ⟨_, _, hp, hold⟩ := ht.hold_iff.mp hf
  exact drip_tendsto_holder ht.tape hp hold A

end

section Solutions

variable {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
  {X : Type u} [MetricSpace X] [WSpace X]
  {f : S → X}

/-- Uniform convergence as soon as the data approximate f throughout disks.
Applicable even if only a subconfiguration satisfies BufferedNet. -/
theorem converge_washed (ht : Tape S) (hf : Continuous f)
    {A : ℝ} (ha : 0 < A) (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h in fine, ∀ (c : ℝ), |Real.log c| ≤ B / √h →
      ∀ {ι : Type} [Finite ι] {P Q : ι → Port S}, Legal P →
        BufferedNet A h c Q → (∀ i, (Q i).disk ⊆ (P i).disk) →
      ∀ {a}, Washed P a f (ε / 3) →
      ∀ {u}, Filled P a u →
        ∀ x, dist (u x) (f x) < ε := by
  have e3 : 0 < ε / 3 := by positivity
  let M := ε / 3 + diam (range f)
  have hm : 0 ≤ M := add_nonneg e3.le diam_nonneg
  obtain ⟨δ, d, uc⟩ := Metric.uniformContinuous_iff_le.mp
    (CompactSpace.uniformContinuous_of_continuous hf) _ e3
  filter_upwards [shield ht ha B hm d 1, fine_loaded (S := S) A,
    fine_small.eventually (gt_mem_nhds e3)]
    with h sh load hh c hc ι fin P Q hp n sub a wash u hu x
  have l : Loaded P := by
    intro y
    obtain ⟨i, hi⟩ := load n.toNet y
    refine ⟨i, ?_⟩
    rw [connectedComponent_eq hi, ← connectedComponent_eq
      ((hp.sound i).component (sub i (Q i).center_mem_disk))]
    exact mem_connectedComponent
  have wx (i : ι) (y : S) (hy : y ∈ (P i).disk) :
      dist (a i) (f y) ≤ ε / 3 := by rw [dist_comm]; exact wash i y hy
  have low (i : ι) (y : S) (hy : y ∈ closedBall x δ) (hi : y ∈ (P i).disk) :
      dist (u y) (f x) ≤ ε / 3 + ε / 3 := by
    rw [hu.eq i hi]
    exact (dist_triangle _ _ _).trans (add_le_add (wx i y hi) (uc hy))
  refine (sh c hc ι Q n x (add_nonneg e3.le e3.le)
    (hu.continuous.dist continuous_const).continuousOn
    (hu.weakHarmonic.sh_dist (WeakHarmonic.const (f x))) ?_ ?_
    (fun i y hy hi => low i y hy (sub i hi))).trans_lt (by rw [pow_one]; linarith only [hh])
  · intro y _
    refine hu.max hp (fun i => ?_) y (l y)
    exact (dist_triangle _ _ _).trans (add_le_add (wx i _ (P i).center_mem_disk)
      (dist_le_diam_of_mem (isCompact_range hf).isBounded (mem_range_self _) (mem_range_self _)))
  · intro y hy off
    obtain ⟨i, hi⟩ := not_forall_not.mp (mt mem_ocean.mpr off)
    exact low i y hy hi

theorem drip_uniform (ht : Tape S) (hf : Continuous f)
    {A : ℝ} (ha : 0 < A) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d in drip S A, ∀ {u}, Filled d.P (sample d.P f) u →
      ∀ x, dist (u x) (f x) < ε := by
  have ep : 0 < ε / 3 := by positivity
  filter_upwards [dripping.eventually (converge_washed ht hf ha 1 he),
    dripping.eventually (washed hf ha ep)] with d cv wash u hu
  exact cv _ (tiny_log _).le d.legal d.n (fun _ => Subset.rfl)
    (wash _ _ d.n _ (fun _ => by rw [dist_self]; positivity)) hu

end Solutions
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery

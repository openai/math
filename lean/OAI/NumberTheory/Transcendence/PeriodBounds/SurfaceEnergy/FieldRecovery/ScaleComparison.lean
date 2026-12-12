module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.ReferenceScales
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Recovery
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.VaryingTargets
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.ChordRegularity

/-!
# Reference scales

Additional backing for §C.7 and fixed holes (*Arithmetic estimates*).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

universe u

section

variable {S : Type} [MetricSpace S] {d : S → S → ℝ≥0∞}

private lemma Close.ge_iff (hd : Close d) {r : ℝ} (hr : r ≤ 1) {x y} :
    ENNReal.ofReal r ≤ d x y ↔ r ≤ dist x y := by
  have h : ENNReal.ofReal r ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hr
  simpa only [le_min_iff, h, true_and, edist_dist,
      ENNReal.ofReal_le_ofReal_iff dist_nonneg] using
    congrArg (fun z => ENNReal.ofReal r ≤ z) (hd x y).symm |>.to_iff

private lemma Close.le_iff (hd : Close d) {r : ℝ} (pos : 0 ≤ r) (hr : r < 1) {x y} :
    d x y ≤ ENNReal.ofReal r ↔ dist x y ≤ r := by
  have h : ENNReal.ofReal r < 1 := by simpa using hr
  simpa only [min_le_iff, not_le.mpr h, false_or, edist_dist,
      ENNReal.ofReal_le_ofReal_iff pos] using
    congrArg (fun z => z ≤ ENNReal.ofReal r) (hd x y).symm |>.to_iff

variable [CompactSpace S] {X : Type u} [MetricSpace X] (f : S → X)

private lemma Close.hold (hd : Close d) {α : ℝ≥0} (hp : 0 < α) :
    (∃ C, HolderWith C α f) ↔
      ∃ C : ℝ≥0, ∀ x y, edist (f x) (f y) ≤ C * d x y ^ (α:ℝ) := by
  have aux {p : S → S → ℝ≥0∞} (hp' : Close p) :
      (∃ C : ℝ≥0, ∀ x y, edist (f x) (f y) ≤ C * p x y ^ (α:ℝ)) ↔
      ∃ C : ℝ≥0, ∀ x y, dist x y < 1 → edist (f x) (f y) ≤ C * edist x y ^ (α:ℝ) := by
    have eq {x y} (h : dist x y < 1) : p x y = edist x y := by
      rw [edist_dist]
      exact le_antisymm ((hp'.le_iff dist_nonneg h).mpr le_rfl)
        ((hp'.ge_iff h.le).mpr le_rfl)
    constructor
    · rintro ⟨C, hc⟩
      exact ⟨C, fun x y h => eq h ▸ hc x y⟩
    rintro ⟨C, hc⟩
    have cf : Continuous f := by
      refine continuous_iff_continuousAt.mpr fun z => ?_
      have hn : HolderOnWith C α f (ball z (1/2)) := fun x hx y hy => hc x y
        ((dist_triangle_right x y z).trans_lt (by
          simpa only [add_halves] using add_lt_add (mem_ball.mp hx) (mem_ball.mp hy)))
      exact (hn.continuousOn hp).continuousAt (ball_mem_nhds _ (by positivity))
    obtain ⟨D, hb⟩ := Metric.isBounded_iff.mp (isCompact_range cf).isBounded
    refine ⟨max C D.toNNReal, fun x y => ?_⟩
    rcases lt_or_ge (dist x y) 1 with h | h
    · rw [eq h]
      exact (hc _ _ h).trans (mul_le_mul' (ENNReal.coe_le_coe.mpr (le_max_left ..)) le_rfl)
    rw [edist_dist]
    refine (ENNReal.ofReal_le_ofReal (hb (mem_range_self _) (mem_range_self _))).trans ?_
    have ge := ENNReal.rpow_le_rpow ((hp'.ge_iff le_rfl).mpr h) α.coe_nonneg
    simp only [ENNReal.ofReal_one, ENNReal.one_rpow] at ge
    rw [ENNReal.ofReal, ← mul_one (D.toNNReal : ℝ≥0∞)]
    exact mul_le_mul' (ENNReal.coe_le_coe.mpr (le_max_right ..)) ge
  exact (aux (p := edist) (fun _ _ => rfl)).trans (aux hd).symm

end

private lemma strict (S : Type) [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S]
    {A : ℝ} (ha : 1 ≤ A) :
    ∀ᶠ h in fine, ∀ (ι : Type) (f : ι → S), Nonempty S →
      Pairwise (fun i j => h / A ≤ dist (f i) (f j)) →
      (∀ x, ∃ i, dist x (f i) ≤ A*h) →
      (∃ i j, i ≠ j ∧ dist (f i) (f j) ≤ 4*A*h) ∧
      (∃ x, ∀ i, h/A/2 ≤ dist x (f i)) := by
  cases isEmpty_or_nonempty S
  · exact Eventually.of_forall (by simp)
  obtain ⟨x⟩ := ‹Nonempty S›
  let := ChartedSpace.locallyPathConnectedSpace ℂ S
  have op := isOpen_connectedComponent (x := x)
  have nc : connectedComponent x ∈ 𝓝 x := op.mem_nhds mem_connectedComponent
  obtain ⟨y, yc, ne⟩ : ∃ y ∈ connectedComponent x, y ≠ x := by
    obtain ⟨t, src, tx, img⟩ := Tile.exists_disk nc (R := 2) (by norm_num)
    have hz : 0 ∈ t.source := by rw [src]; norm_num
    have ho : 1 ∈ t.source := by rw [src]; norm_num [mem_ball]
    exact ⟨t 1, img (t.map_source ho), fun e => one_ne_zero (t.injOn ho hz (e.trans tx.symm))⟩
  have dst : 0 < dist y x / 3 := by
    exact div_pos (dist_pos.mpr ne) (by norm_num)
  obtain ⟨δ, e, sub⟩ := Metric.mem_nhds_iff.mp nc
  have lim : Tendsto (fun h => A*h) fine (𝓝 0) := by simpa using fine_small.const_mul A
  filter_upwards [fine_pos, lim.eventually (gt_mem_nhds e), lim.eventually (gt_mem_nhds dst)]
    with h hh near far ι f _ sep cover
  obtain ⟨i, di⟩ := cover x
  rw [dist_comm] at di
  have get : Icc 0 (2*A*h) ⊆ range (fun z => dist z (f i)) := calc
    _ ⊆ Icc (dist (f i) (f i)) (dist y (f i)) :=
      Icc_subset_Icc (dist_self _).le (by linarith only [dist_triangle y (f i) x, di, far])
    _ ⊆ _ := (isPreconnected_connectedComponent.intermediate_value
      (sub (di.trans_lt near)) yc (continuous_id.dist continuous_const).continuousOn).trans
      (image_subset_range _ _)
  have hp := zero_lt_one.trans_le ha
  have hp' : 0 < A*h := mul_pos hp hh
  constructor
  · obtain ⟨z, dz⟩ := get (right_mem_Icc.mpr (by positivity))
    change dist z (f i) = _ at dz
    obtain ⟨j, dj⟩ := cover z
    refine ⟨i, j, ?_, ?_⟩
    · rintro rfl
      linarith only [dz, dj, hp']
    · linarith only [dz, dj, hp', dist_triangle_left (f i) (f j) z]
  obtain ⟨z, dz⟩ := get (show h/A/2 ∈ Icc 0 (2*A*h) from
    ⟨by positivity, by linarith only [div_le_self hh.le ha, le_mul_of_one_le_left hh.le ha, hh]⟩)
  change dist z (f i) = _ at dz
  refine ⟨z, fun j => ?_⟩
  rcases eq_or_ne i j with rfl | ne
  · exact dz.ge
  linarith only [sep ne, dist_triangle_left (f i) (f j) z, dz]

theorem Traces.of_prerequisites : Traces.{u} where
  lengths p hp := by
    have pos (x y) (t) (h : p x y t) : 0 ≤ t := by
      by_contra! lt
      exact dist_nonneg.not_gt ((hp x y 0 zero_le_one).mpr ⟨t,h,lt⟩)
    have eq : Close (unspool p) := by
      intro x y
      refine eq_of_forall_gt_iff fun s => ?_
      rw [min_lt_iff, min_lt_iff]
      rcases lt_or_ge 1 s with lt|le
      · exact iff_of_true (.inl lt) (.inl lt)
      let r := s.toReal
      have sr : ENNReal.ofReal r = s := ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by simp) le)
      rw [or_iff_right le.not_gt, or_iff_right le.not_gt, ← sr, edist_dist,
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg,
        hp x y r (by simpa using ENNReal.toReal_mono (by simp) le), unspool, iInf_lt_iff]
      refine exists_congr fun t => ?_
      rw [iInf_lt_iff, ← exists_prop]
      exact exists_congr fun h => (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (pos _ _ _ h)).symm
    refine ⟨eq, fun x y => ⟨pos x y, fun h => ?_⟩⟩
    have lt : edist x y < 1 := by
      rw [edist_dist, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg]
      exact h
    have e := eq x y
    rw [min_eq_right lt.le] at e
    rcases min_choice 1 (unspool p x y) with hr|hr
    · exact (lt.ne (e.trans hr)).elim
    exact (e.trans hr).symm
  tame ht := ⟨ht.tape, fun _ => ⟨ht.hold_iff, ht.lip_iff⟩⟩
  holders _ := ⟨Lip.hold, fun hf => ⟨hf.continuous, fun hp => hf.comp_hol hp⟩⟩
  uncapped d hd _ _ f := by
    constructor
    · constructor
      · rintro ⟨C, α, pos, h⟩
        obtain ⟨D, k⟩ := (hd.hold f pos).mp ⟨C,h⟩
        exact ⟨D,α,pos,k⟩
      · rintro ⟨C, α, pos, h⟩
        obtain ⟨D, k⟩ := (hd.hold f pos).mpr ⟨C,h⟩
        exact ⟨D,α,pos,k⟩
    · simpa only [holderWith_one, NNReal.coe_one, ENNReal.rpow_one] using
        hd.hold f zero_lt_one
  tiny := tiny_fine
  transfer {S} _ _ _ _ d hd A ha := by
    have hp := zero_lt_one.trans_le ha
    have limit : Tendsto (fun h => 4*A*h) fine (𝓝 0) := by simpa using fine_small.const_mul (4*A)
    filter_upwards [limit.eventually (gt_mem_nhds zero_lt_one), fine_pos, strict S ha]
      with h four pos cmp
    have small : A*h < 1 := by linarith only [four]
    have le := (div_le_self pos.le ha).trans (le_mul_of_one_le_left pos.le ha)
    refine ⟨⟨by positivity, le⟩, ?_, fun c ι P n hs => ?_⟩
    · intro r hr x y
      have r1 := hr.2.trans_lt small
      exact ⟨hd.le_iff hr.1 r1, hd.ge_iff r1.le⟩
    · have smaller := le.trans_lt small
      obtain ⟨⟨i,j,e,le⟩,x,hx⟩ := cmp _ _ hs n.sep n.cover
      have half : h/A/2 ≤ 1 := by linarith only [smaller]
      exact ⟨⟨i,j,e,(hd.le_iff (by positivity) four).mpr le⟩, x, fun k =>
        (hd.ge_iff half).mpr (hx k)⟩

theorem Records.of_prerequisites [Water.{u}] [Charge.{u}] [SurfaceCosts.{u}] :
    Records.{u} := by
  intro S _ _ _ _ X _ _ _ _ _ _ _ ι _ P hp a
  exact ⟨fun _ hf => SurfaceCosts.temper.fee_le hp hf a,
    fun _ hu => ⟨(Water.supply hp X).lip hu, SurfaceCosts.temper.filled hp hu⟩,
    fun hq k sub => replace_fee hp hq k sub a⟩

universe v

-- Adapt Gauge step (Curtain).
theorem CrossGauge.of_prerequisites [Water.{u}] (rule : NormalizedGauge.{u,v}) : CrossGauge.{u,v} := by
  intro S _ _ _ _ X _ _ _ _ _ _ _ Y _ _ _ _ _ _ _
    ht A r tends J finite Q etch f f' g g' hf hf' hg hg' K k ef eg localTests
  let Ω (n : ℕ) (ι : Type) [Finite ι] (P : ι → Port S) : Prop :=
    ∃ m, n ≤ m ∧ (⟨ι, P⟩ : (i : Type) × (i → Port S)) = ⟨J m, Q m⟩
  have start : ∀ᶠ n in atTop, ∀ x ∈ K, ∃ V G, x ∈ V ∧ LocalGauge (Ω n) f f' g g' V G := by
    refine gather k fun x hx => ?_
    obtain ⟨V, G, c, D, α, op, vx, sub, pos, rigid, control, trials⟩ := localTests x hx
    refine ⟨V, op.mem_nhds vx, ?_⟩
    filter_upwards [eventually_forall_ge_atTop.mpr trials] with n good y hy
    refine ⟨V, G, hy, op, rigid, ?_, c, sub, D, α, pos, control⟩
    rintro ι fin P legal load ⟨m, ge, e⟩ u ⟨t, hu⟩
    cases e
    have s := (Water.supply legal X).solve (sample (Q m) (fun z => chord (f z) (f' z) t))
    rw [show u = _ from funext fun z => hu.unique legal s (load z)]
    exact good m ge t
  obtain ⟨n, h⟩ := start.exists
  refine rule ht (Ω n) ⟨⟨hf, hf', hg, hg'⟩, K, k, ef, eg, h⟩ A fun bad => ?_
  obtain ⟨m, ge, no⟩ := ((eventually_ge_atTop n).and (tends.eventually bad)).exists
  exact no ⟨_, finite m, _, etch m, m, ge, rfl⟩

theorem RelativeScaleLimit.of_prerequisites [Spring.{u,u}] : RelativeScaleLimit.{u} := by
  intro S _ _ _ _ X _ _ _ _ _ _ _ s _
  have hp : 0 < s := Fact.out
  have : PureSpace (Zoom s X) := zoom_pure _
  have lip : LipschitzWith ⟨s,hp.le⟩ (Zoom.mk : X → Zoom s X) :=
    LipschitzWith.of_dist_le_mul fun _ _ => le_rfl
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    fun _ hf => ⟨hf.thenLocal lip.locallyLipschitz,
      cost_similarity _ _ _ hp.le (fun _ _ => rfl) Zoom.wMap_mk⟩⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery

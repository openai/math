module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.PositiveCoframes
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The integral of directional speed

For the energy LSC argument of *Arithmetic estimates* §C.7, we look first at
the *speed*, not squared. LSC of its integral (even over
measurable subsets) follows from a displacement bound on a
slightly larger region, by increment subdivision.

Related (subdivision): IteratedPeriods.LoopOrbitEnergy, for an
orbit-action setting with square displacements. Here we work with
integrated displacements in coordinates and translation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity

open MeasureTheory Set Filter
open scoped Topology NNReal
open OAI.NumberTheory.Transcendence.Schanuel.CAT

universe u

/-- Compact region. -/
structure Plate (s : Set ℂ) : Prop where
  compact : IsCompact s
  inner : s =ᵐ[volume] interior s

variable {X : Type u} [MetricSpace X] {s t : Set ℂ}

/-- Speed at a point. -/
def speed (f : ℂ → X) (z v : ℂ) : ℝ :=
  √(quad (qField f z) v)

lemma speed_nonneg (f : ℂ → X) (z v : ℂ) : 0 ≤ speed f z v := Real.sqrt_nonneg _

lemma speed_sq (f : ℂ → X) (z v : ℂ) :
    speed f z v ^ 2 = quad (qField f z) v :=
  Real.sq_sqrt (quad_nonneg (qField_pos ..) _)

lemma speed_zero (f : ℂ → X) (z : ℂ) : speed f z 0 = 0 := by simp [speed, quad]

lemma speed_smul (f : ℂ → X) (z : ℂ) (a : ℝ) (v : ℂ) :
    speed f z (a • v) = |a| * speed f z v := by
  unfold speed quad
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← pow_two,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

variable {L : ℝ≥0} {f : ℂ → X}

namespace Plate

lemma measurableSet (hs : Plate s) : MeasurableSet s := hs.compact.measurableSet

lemma finiteMeasure (hs : Plate s) : IsFiniteMeasure (volume.restrict s) :=
  ⟨by simpa using hs.compact.measure_lt_top (μ := volume)⟩

lemma const (hs : Plate s) {E : Type*} [NormedAddCommGroup E] (x : E) :
    IntegrableOn (fun _ => x) s :=
  letI := hs.finiteMeasure
  integrable_const x

lemma ae_nhds (hs : Plate s) : ∀ᵐ z ∂volume.restrict s, s ∈ 𝓝 z := by
  rw [Measure.restrict_congr_set hs.inner]
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with z hz
  exact mem_interior_iff_mem_nhds.mp hz

variable [Space X]

lemma md (hs : Plate s) (hf : LipschitzOnWith L f s) :
    ∀ᵐ z ∂volume.restrict s, HasMDAt f (speed f z) z := by
  filter_upwards [ae_hasQAt_qField hs.inner (locally_of_lipschitzOnWith hf)] with z h
  exact h.hasMDAt

lemma speed_bound (hs : Plate s) (hf : LipschitzOnWith L f s) :
    ∀ᵐ z ∂volume.restrict s, ∀ v, speed f z v ≤ L * ‖v‖ := by
  filter_upwards [hs.md hf, hs.ae_nhds] with z h hz using h.lipschitz_bound hf hz

lemma speed_lip (hs : Plate s) (hf : LipschitzOnWith L f s) :
    ∀ᵐ z ∂volume.restrict s, ∀ v w, |speed f z v - speed f z w| ≤ L * ‖v - w‖ := by
  filter_upwards [hs.md hf, hs.speed_bound hf] with z h hb v w
  exact (abs_sub_map_le_sub h.seminorm v w).trans (hb _)

lemma speed_meas (hs : Plate s) (hf : LipschitzOnWith L f s)
    {v : ℂ → ℂ} (hv : AEMeasurable v (volume.restrict s)) :
    AEMeasurable (fun z => speed f z (v z)) (volume.restrict s) :=
  continuous_quad.sqrt.measurable.comp_aemeasurable
    ((aemeasurable_qField hs.inner (locally_of_lipschitzOnWith hf)).prodMk hv)

lemma speed_int (hs : Plate s) (hf : LipschitzOnWith L f s)
    {v : ℂ → ℂ} (hv : IntegrableOn v s) :
    IntegrableOn (fun z => speed f z (v z)) s := by
  refine (hv.norm.const_mul (L : ℝ)).mono
    (hs.speed_meas hf hv.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [hs.speed_bound hf] with z h
  rw [Real.norm_of_nonneg (speed_nonneg ..), Real.norm_of_nonneg (by positivity)]
  exact h _

end Plate

/-! ## Small displacements -/

def increment (f : ℂ → X) (v : ℂ) (r : ℝ) (z : ℂ) : ℝ :=
  dist (f z) (f (z + r • v)) / r

variable {v : ℂ} {r : ℝ} {k : Set ℂ}

/-- There's room for displacement from k while staying inside s. -/
def Room (k s : Set ℂ) (v : ℂ) (r : ℝ) : Prop :=
  ∀ δ ∈ Icc 0 r, MapsTo (· + δ • v) k s

lemma eventually_room (hk : IsCompact k) (hks : k ⊆ interior s) (v : ℂ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Room k s v r := by
  obtain ⟨ε, he, h⟩ := hk.exists_cthickening_subset_open isOpen_interior hks
  filter_upwards [((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const ‖v‖).eventually_lt_const
    (show (0 : ℝ) * ‖v‖ < ε by simpa)] with r hr δ hδ z hz
  apply h.trans interior_subset
  apply Metric.mem_cthickening_of_dist_le _ _ _ _ hz
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.1]
  exact (mul_le_mul_of_nonneg_right hδ.2 (norm_nonneg _)).trans hr.le

lemma increment_cont (hf : ContinuousOn f s) (hks : k ⊆ s)
    (hr : MapsTo (· + r • v) k s) : ContinuousOn (increment f v r) k :=
  (continuous_dist.comp_continuousOn ((hf.mono hks).prodMk
    (hf.comp (by fun_prop) hr))).div_const r

lemma limit_increment [Space X] (hf : LipschitzOnWith L f s)
    (hk : IsCompact k) (hks : k ⊆ interior s) (v : ℂ) :
    Tendsto (fun r => ∫ z in k, increment f v r z) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ z in k, speed f z v)) := by
  have hk' := hks.trans interior_subset
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => L * ‖v‖)
  · filter_upwards [eventually_room hk hks v, self_mem_nhdsWithin] with r hr (h : 0 < r)
    exact (increment_cont hf.continuousOn hk' (hr _ ⟨h.le, le_rfl⟩)).aestronglyMeasurable
      hk.measurableSet
  · filter_upwards [eventually_room hk hks v, self_mem_nhdsWithin] with r hr (h : 0 < r)
    filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
    rw [increment, Real.norm_of_nonneg (by positivity), div_le_iff₀ h]
    refine (hf.dist_le_mul _ (hk' hz) _ (hr _ ⟨h.le, le_rfl⟩ hz)).trans ?_
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h.le]
    exact le_of_eq (by ring)
  · exact integrableOn_const hk.measure_lt_top.ne
  · have hq := ae_hasQAt_qField_open isOpen_interior
      (locally_of_lipschitzOnWith (hf.mono interior_subset))
    filter_upwards [ae_mono (Measure.restrict_mono hks le_rfl) hq] with z hz
    unfold increment
    simpa only [speed, dist_comm _ (f z)] using hz.hasMDAt.speed v

/-- A displacement integral can be paid by the speed integral on a region
containing the sweep. -/
theorem increment_le [Space X] (hf : LipschitzOnWith L f s)
    (hk : IsCompact k) (ht : IsCompact t) (hts : t ⊆ interior s)
    (hr : 0 < r) (room : Room k t v r) :
    (∫ z in k, increment f v r z) ≤ ∫ z in t, speed f z v := by
  have ht' := hts.trans interior_subset
  have hk' : k ⊆ s :=
    fun _ hz => ht' (by simpa using room 0 ⟨le_rfl, hr.le⟩ hz)
  have hi := (increment_cont hf.continuousOn hk'
    ((room _ ⟨hr.le, le_rfl⟩).mono_right ht')).integrableOn_compact hk (μ := volume)
  -- Break r into n steps.
  have lim : Tendsto (fun n : ℕ => r / n) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      (by filter_upwards [eventually_gt_atTop 0] with n hn; change 0 < r / (n : ℝ); positivity)
  refine ge_of_tendsto ((limit_increment hf ht hts v).comp lim) ?_
  filter_upwards [eventually_gt_atTop 0, lim.eventually (eventually_room ht hts v)] with n hn step
  let d := r / (n : ℝ)
  let F := increment f v d
  change _ ≤ ∫ z in t, F z
  have hn' : 0 < (n : ℝ) := by positivity
  have hd : 0 < d := by unfold d; positivity
  have hnd : n * d = r := by unfold d; field_simp
  have hc : ContinuousOn F t :=
    increment_cont hf.continuousOn ht' (step _ ⟨hd.le, le_rfl⟩)
  let a (i : ℕ) := ((i : ℝ) * d) • v
  let N := Finset.range n
  have hm (i : ℕ) (hi : i ∈ N) : MapsTo (· + a i) k t :=
    room _ ⟨by positivity,
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_range.mp hi).le) hd.le).trans_eq hnd⟩
  have hi' (i : ℕ) (hi : i ∈ N) : IntegrableOn (fun z => F (z + a i)) k :=
    (hc.comp (by fun_prop) (hm i hi)).integrableOn_compact hk
  apply le_of_mul_le_mul_right _ hn'
  calc
    _ ≤ ∫ z in k, ∑ i ∈ N, F (z + a i) := by
      rw [← integral_mul_const]
      apply integral_mono (hi.mul_const _) (integrable_finsetSum _ hi')
      intro z
      change increment f v r z * n ≤ ∑ i ∈ N, F (z + a i)
      apply le_of_mul_le_mul_right _ hd
      rw [mul_assoc, hnd, increment, div_mul_cancel₀ _ hr.ne', Finset.sum_mul]
      have h := dist_le_range_sum_dist (fun i => f (z + a i)) n
      rw [show a 0 = 0 by simp [a], add_zero, show a n = r • v by simp only [a, hnd]] at h
      refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      rw [show a (i + 1) = a i + d • v by simp only [a, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul, add_smul], ← add_assoc]
      exact (div_mul_cancel₀ _ hd.ne').symm
    _ ≤ ∑ _i ∈ N, ∫ z in t, F z := by
      rw [integral_finsetSum _ hi']
      apply Finset.sum_le_sum
      intro i hi
      rw [← (measurePreserving_add_right volume (a i)).setIntegral_image_emb
        (Homeomorph.addRight (a i)).measurableEmbedding F]
      exact setIntegral_mono_set (hc.integrableOn_compact ht)
        (Eventually.of_forall fun _ => div_nonneg dist_nonneg hd.le)
        (Eventually.of_forall (hm i hi).image_subset)
    _ = _ := by simp [N, mul_comm]

/-! ## Speed in constant direction -/

variable {J : Type*} {l : Filter J}
    {Y : J → Type*} [∀ j, MetricSpace (Y j)]

/-- Approach on one face. -/
structure FaceConvergence (l : Filter J) (L : ℝ≥0) (s : Set ℂ)
    (u : ∀ j, ℂ → Y j) (f : ℂ → X) : Prop where
  plate : Plate s
  bound : ∀ᶠ j in l, LipschitzOnWith L (u j) s
  pair : ∀ z ∈ s, ∀ w ∈ s, Tendsto (fun j => dist (u j z) (u j w)) l (𝓝 (dist (f z) (f w)))

namespace FaceConvergence

variable [l.NeBot] {u : ∀ j, ℂ → Y j}

lemma lip (h : FaceConvergence l L s u f) : LipschitzOnWith L f s :=
  LipschitzOnWith.of_dist_le_mul fun z hz w hw =>
    le_of_tendsto (h.pair z hz w hw) (h.bound.mono fun _ hu => hu.dist_le_mul z hz w hw)

lemma eventually_lower (h : FaceConvergence l L s u f) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in l, ∀ z ∈ s, ∀ w ∈ s, dist (f z) (f w) ≤ dist (u j z) (u j w) + ε := by
  obtain ⟨δ, hd, hd'⟩ := exists_pos_mul_lt he (8 * (L : ℝ))
  obtain ⟨b, hb, hbf, covers⟩ := h.plate.compact.finite_cover_balls hd
  have conv : ∀ᶠ j in l, ∀ p ∈ b, ∀ q ∈ b,
      dist (f p) (f q) - ε / 2 < dist (u j p) (u j q) :=
    (eventually_all_finite hbf).mpr fun p hp => (eventually_all_finite hbf).mpr fun q hq =>
      (h.pair p (hb hp) q (hb hq)).eventually_const_lt (sub_lt_self _ (half_pos he))
  filter_upwards [conv, h.bound] with j hj hu z hz w hw
  obtain ⟨p, hp, hp' : dist z p < δ⟩ := mem_iUnion₂.mp (covers hz)
  obtain ⟨q, hq, hq' : dist w q < δ⟩ := mem_iUnion₂.mp (covers hw)
  have h₁ := dist_triangle4 (f z) (f p) (f q) (f w)
  have h₂ := dist_triangle4 (u j p) (u j z) (u j w) (u j q)
  rw [dist_comm (f q)] at h₁
  rw [dist_comm (u j p) (u j z)] at h₂
  linarith only [hj p hp q hq, h₁, h₂, hd',
    mul_le_mul_of_nonneg_left hp'.le L.coe_nonneg,
    mul_le_mul_of_nonneg_left hq'.le L.coe_nonneg,
    hu.dist_le_mul z hz p (hb hp), hu.dist_le_mul w hw q (hb hq),
    h.lip.dist_le_mul z hz p (hb hp), h.lip.dist_le_mul w hw q (hb hq)]

variable [Space X] [∀ j, Space (Y j)]

private lemma loss (hs : Plate s) (hf : LipschitzOnWith L f s)
    (hk : IsCompact k) (hkt : k ⊆ t) (hts : t ⊆ s)
    (v : ℂ) {δ : ℝ} (hd : 0 ≤ δ) (h : volume (t \ k) ≤ ENNReal.ofReal δ) :
    ∫ z in t, speed f z v ≤ (∫ z in k, speed f z v) + L * ‖v‖ * δ := by
  have hfi : IntegrableOn (fun z => speed f z v) s := hs.speed_int hf (hs.const _)
  have hds : t \ k ⊆ s := sdiff_subset.trans hts
  rw [add_comm, ← sub_le_iff_le_add,
    ← setIntegral_sdiff hk.measurableSet (hfi.mono_set hts) hkt]
  calc
    _ ≤ ∫ _z in t \ k, (L : ℝ) * ‖v‖ :=
      integral_mono_ae (hfi.mono_set hds) ((hs.const _).mono_set hds)
        (ae_restrict_of_ae_restrict_of_subset hds ((hs.speed_bound hf).mono fun _ hz => hz _))
    _ ≤ _ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hd h) (by positivity)

private lemma speed_expanded (h : FaceConvergence l L s u f) (hk : IsCompact k)
    (ht : IsCompact t) (hkt : k ⊆ interior t) (hts : t ⊆ interior s)
    (v : ℂ) {a : ℝ} (ha : a < ∫ z in k, speed f z v) :
    ∀ᶠ j in l, a < ∫ z in t, speed (u j) z v := by
  have hks := hkt.trans (interior_subset.trans hts)
  obtain ⟨r, hr0, room, hr⟩ :=
    (eventually_mem_nhdsWithin.and ((eventually_room hk hkt v).and
      ((limit_increment h.lip hk hks v).eventually_const_lt ha))).exists
  change 0 < r at hr0
  have hm := (room _ ⟨hr0.le, le_rfl⟩).mono_right (hts.trans interior_subset)
  have hks' := hks.trans interior_subset
  obtain ⟨ε, he, he'⟩ := exists_pos_mul_lt (sub_pos.mpr hr) (volume.real k)
  filter_upwards [h.bound, h.eventually_lower (mul_pos he hr0)] with j hju hj
  refine lt_of_lt_of_le ?_ (increment_le hju hk ht hts hr0 room)
  apply lt_of_add_lt_add_right
  calc
    a + (volume.real k * ε) < ∫ z in k, increment f v r z :=
      by linarith only [he']
    _ ≤ _ := by
      have hi := (increment_cont hju.continuousOn hks' hm).integrableOn_compact hk (μ := volume)
      rw [← smul_eq_mul, ← setIntegral_const, ← integral_add hi
        ((h.plate.const ε).mono_set hks')]
      refine setIntegral_mono_on
        ((increment_cont h.lip.continuousOn hks' hm).integrableOn_compact hk)
        (hi.add ((h.plate.const _).mono_set hks')) hk.measurableSet fun z hz => ?_
      rw [increment, increment, div_le_iff₀ hr0, add_mul, div_mul_cancel₀ _ hr0.ne']
      exact hj z (hks' hz) _ (hm hz)

private lemma speed_set_aux (h : FaceConvergence l L s u f) (ht : MeasurableSet t) (hts : t ⊆ interior s)
    (v : ℂ) {a : ℝ} (ha : a < ∫ z in t, speed f z v) :
    ∀ᶠ j in l, a < ∫ z in t, speed (u j) z v := by
  obtain ⟨δ, hd, hd'⟩ := exists_pos_mul_lt (sub_pos.mpr ha) (2 * (L * ‖v‖))
  have he := (ENNReal.ofReal_pos.mpr hd).ne'
  have ht' := hts.trans interior_subset
  obtain ⟨k, hkt, hk, -, hl⟩ := ht.exists_isCompact_isClosed_sdiff_lt (μ := volume)
    (measure_ne_top_of_subset ht' h.plate.compact.measure_lt_top.ne) he
  obtain ⟨g, hkg, hg, -, hlg⟩ :=
    hk.measurableSet.exists_isOpen_sdiff_lt (μ := volume) hk.measure_lt_top.ne he
  obtain ⟨b, hb, hkb, hbg⟩ := exists_compact_between hk (hg.inter isOpen_interior)
    (subset_inter hkg (hkt.trans hts))
  have hbs := hbg.trans inter_subset_right
  have hk' : a + L * ‖v‖ * δ < ∫ z in k, speed f z v := by
    linarith only [hd', loss h.plate h.lip hk hkt ht' v hd.le hl.le]
  filter_upwards [h.bound, h.speed_expanded hk hb hkb hbs v hk'] with j hju hj
  have loss' := loss h.plate hju hk (hkb.trans interior_subset) (hbs.trans interior_subset) v hd.le
    ((measure_mono (sdiff_subset_sdiff (hbg.trans inter_subset_left) Subset.rfl)).trans hlg.le)
  exact (lt_of_add_lt_add_right (hj.trans_le loss')).trans_le (setIntegral_mono_set
    ((h.plate.speed_int hju (h.plate.const v)).mono_set ht')
    (Eventually.of_forall fun _ => speed_nonneg _ _ _) (Eventually.of_forall hkt))

/-- LSC for speed integrals. -/
theorem speed_set (h : FaceConvergence l L s u f) (ht : MeasurableSet t) (hts : t ⊆ s)
    (v : ℂ) {a : ℝ} (ha : a < ∫ z in t, speed f z v) :
    ∀ᶠ j in l, a < ∫ z in t, speed (u j) z v := by
  have e : t =ᵐ[volume] (t ∩ interior s : Set ℂ) := by
    nth_rw 1 [← inter_eq_self_of_subset_left hts]
    exact EventuallyEqSet.inter .rfl h.plate.inner
  rw [Measure.restrict_congr_set e] at ha ⊢
  exact h.speed_set_aux (ht.inter isOpen_interior.measurableSet) inter_subset_right v ha

end FaceConvergence

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity

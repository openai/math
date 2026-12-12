module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.Speed
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# LSC for velocity fields

Continuing the integrated speed LSC argument, pass to simple then
integrable direction fields. By re-weighting/dilating one gets LSC
for *squared* speed, too, even strong convergence of speed when the
squared integrals converge.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity

open MeasureTheory Set Filter
open scoped Topology NNReal
open OAI.NumberTheory.Transcendence.Schanuel.CAT

variable {J : Type*} {l : Filter J}

/-- Real bound on (possibly extended) liminf. -/
def Beat (l : Filter J) (x : ℝ) (f : J → ℝ) : Prop :=
  ∀ r < x, ∀ᶠ j in l, r < f j

namespace Beat

section

variable {x y : ℝ} {f g : J → ℝ}

lemma congr (h : Beat l x f) (hxy : x = y) (hfg : f =ᶠ[l] g) : Beat l y g := by
  subst y
  intro r hr
  filter_upwards [h r hr, hfg] with j hj e using e ▸ hj

lemma add (h : Beat l x f) (h' : Beat l y g) :
    Beat l (x + y) (fun j => f j + g j) := by
  intro r hr
  obtain ⟨a, ha, ha'⟩ := exists_between (sub_lt_iff_lt_add.mpr hr)
  filter_upwards [h _ ha', h' (r - a) (by linarith only [ha])] with j hj hj'
  linarith only [hj, hj']

lemma split (h : Beat l x f) (h' : Beat l y g)
    (ht : Tendsto (fun j => f j + g j) l (𝓝 (x + y))) :
    Tendsto f l (𝓝 x) := by
  refine tendsto_order.2 ⟨h, fun r hr => ?_⟩
  obtain ⟨a, ha, ha'⟩ := exists_between (show x + y - r < y by linarith only [hr])
  filter_upwards [h' _ ha', ht.eventually_lt_const (show x + y < a + r from
    sub_lt_iff_lt_add.mp ha)] with j hj hj'
  linarith only [hj, hj']

lemma le [l.NeBot] (h : Beat l x f) (ht : Tendsto f l (𝓝 y)) : x ≤ y :=
  le_of_forall_lt_imp_le_of_dense fun _ hr => ge_of_tendsto ht ((h _ hr).mono fun _ => le_of_lt)

end

variable {ι : Type*} {s : Finset ι} {x : ι → ℝ} {f : ι → J → ℝ}

lemma sum (s : Finset ι) (h : ∀ i, Beat l (x i) (f i)) :
    Beat l (∑ i ∈ s, x i) (fun j => ∑ i ∈ s, f i j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact fun r hr => Eventually.of_forall fun _ => hr
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (h i).add ih

lemma split_sum (h : ∀ i, Beat l (x i) (f i))
    (ht : Tendsto (fun j => ∑ i ∈ s, f i j) l (𝓝 (∑ i ∈ s, x i)))
    {a : ι} (ha : a ∈ s) :
    Tendsto (f a) l (𝓝 (x a)) := by
  classical
  apply (h a).split (sum (s.erase a) h)
  rw [Finset.add_sum_erase _ _ ha]
  exact ht.congr fun j => (Finset.add_sum_erase s (fun i => f i j) ha).symm

end Beat

variable {s t : Set ℂ} {L : ℝ≥0} {X : Type*} [MetricSpace X] [Space X]
    {Y : J → Type*} [∀ j, MetricSpace (Y j)] [∀ j, Space (Y j)]
    {f : ℂ → X} {u : ∀ j, ℂ → Y j}

namespace Plate

private lemma simple (hs : Plate s) (hf : LipschitzOnWith L f s)
    (ht : MeasurableSet t) (hts : t ⊆ s) (v : SimpleFunc ℂ ℂ) (hv : IntegrableOn v s) :
    (∫ z in t, speed f z (v z)) =
      ∑ a ∈ v.range, ∫ z in t ∩ (v ⁻¹' {a}), speed f z a := by
  let b a := t ∩ (v ⁻¹' {a})
  have hb a : MeasurableSet (b a) := ht.inter (v.measurable (measurableSet_singleton a))
  calc
    _ = ∫ z in ⋃ a ∈ v.range, b a, speed f z (v z) := by
      rw [show (⋃ a ∈ v.range, b a) = t from Subset.antisymm
        (iUnion₂_subset fun _ _ => inter_subset_left) (fun z hz =>
          mem_iUnion₂.mpr ⟨v z, v.mem_range_self z, hz, rfl⟩)]
    _ = ∑ a ∈ v.range, ∫ z in b a, speed f z (v z) :=
      integral_biUnion_finset _ (fun _ _ => hb _)
        (fun _ _ _ _ h => disjoint_left.mpr fun _ ha ha' => h
          (Eq.trans (Eq.symm ha.2) ha'.2))
        (fun _ _ => (hs.speed_int hf hv).mono_set (inter_subset_left.trans hts))
    _ = _ := Finset.sum_congr rfl fun a _ => setIntegral_congr_fun (hb a) fun z hz =>
      congrArg _ hz.2

open scoped ENNReal in
private lemma velocity_gap (hs : Plate s) (hf : LipschitzOnWith L f s)
    (hts : t ⊆ s) {v w : ℂ → ℂ} (hv : IntegrableOn v s) (hw : IntegrableOn w s)
    {δ : ℝ} (hd : 0 ≤ δ) (h : eLpNorm (v - w) 1 (volume.restrict s) ≤ ENNReal.ofReal δ) :
    |(∫ z in t, speed f z (v z)) - ∫ z in t, speed f z (w z)| ≤ L * δ := by
  have hi := (hv.sub hw).norm
  rw [← integral_sub ((hs.speed_int hf hv).mono_set hts) ((hs.speed_int hf hw).mono_set hts)]
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ z in t, L * ‖(v - w) z‖ :=
      norm_integral_le_of_norm_le ((IntegrableOn.mono_set hi hts).const_mul _)
        (ae_restrict_of_ae_restrict_of_subset hts
          ((hs.speed_lip hf).mono fun _ h => h _ _))
    _ ≤ _ := by
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
      refine (setIntegral_mono_set hi (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall hts)).trans ?_
      rw [integral_norm_eq_lintegral_enorm (hv.sub hw).aestronglyMeasurable,
        ← eLpNorm_one_eq_lintegral_enorm (hv.sub hw).aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal hd h

end Plate

namespace FaceConvergence

variable [l.NeBot]

private lemma beat_simple (h : FaceConvergence l L s u f) (ht : MeasurableSet t) (hts : t ⊆ s)
    (v : SimpleFunc ℂ ℂ) (hv : IntegrableOn v s) :
    Beat l (∫ z in t, speed f z (v z)) (fun j => ∫ z in t, speed (u j) z (v z)) := by
  let hb a := t ∩ (v ⁻¹' {a})
  have hbeat (a : ℂ) :
      Beat l (∫ z in hb a, speed f z a) (fun j => ∫ z in hb a, speed (u j) z a) :=
    fun _ => h.speed_set (ht.inter (v.measurable (measurableSet_singleton _)))
      (inter_subset_left.trans hts) _
  exact (Beat.sum v.range hbeat).congr (h.plate.simple h.lip ht hts v hv).symm
    (h.bound.mono fun _ hu => (h.plate.simple hu ht hts v hv).symm)

lemma beat_speed (h : FaceConvergence l L s u f) (ht : MeasurableSet t) (hts : t ⊆ s)
    {v : ℂ → ℂ} (hv : IntegrableOn v s) :
    Beat l (∫ z in t, speed f z (v z)) (fun j => ∫ z in t, speed (u j) z (v z)) := by
  intro r hr
  obtain ⟨δ, hd, hd'⟩ := exists_pos_mul_lt (sub_pos.mpr hr) (2 * L)
  obtain ⟨w, hw, hwi⟩ := (memLp_one_iff_integrable.mpr hv).exists_simpleFunc_eLpNorm_sub_lt
    ENNReal.one_ne_top (ENNReal.ofReal_pos.mpr hd).ne'
  have hi := memLp_one_iff_integrable.mp hwi
  have hf := h.plate.velocity_gap h.lip hts hv hi hd.le hw.le
  filter_upwards [h.beat_simple ht hts w hi (r + L * δ)
    (by linarith only [hd', (abs_le.mp hf).2]), h.bound] with j hj hu
  linarith only [hj, (abs_le.mp (h.plate.velocity_gap hu hts hv hi hd.le hw.le)).1]

end FaceConvergence

/-! ## Squared speeds -/

variable {v : ℂ → ℂ}

lemma Plate.velocity_two (hs : Plate s) (hf : LipschitzOnWith L f s)
    (hv : MemLp v 2 (volume.restrict s)) :
    MemLp (fun z => speed f z (v z)) 2 (volume.restrict s) := by
  refine (hv.norm.const_mul (L : ℝ)).mono
    (hs.speed_meas hf hv.aestronglyMeasurable.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [hs.speed_bound hf] with z hz
  rw [Real.norm_of_nonneg (speed_nonneg ..)]
  exact (hz _).trans (le_abs_self _)

namespace FaceConvergence

variable [l.NeBot]

/-- LSC for squared velocity integrals, with a defect. -/
lemma sharp (h : FaceConvergence l L s u f) (ht : MeasurableSet t) (hts : t ⊆ s)
    (hv : MemLp v 2 (volume.restrict s)) :
    Beat l (∫ z in t, speed f z (v z) ^ 2) (fun j =>
      (∫ z in t, speed (u j) z (v z) ^ 2) -
       ∫ z in t, (speed (u j) z (v z) - speed f z (v z)) ^ 2) := by
  intro r hr
  have mf := h.plate.velocity_two h.lip hv
  let w z := (2 * speed f z (v z)) • v z
  have hw : IntegrableOn w s := memLp_one_iff_integrable.mp ((mf.const_mul 2).smul hv)
  have fi := mf.integrable_sq.mono_measure (Measure.restrict_mono hts le_rfl)
  have d z : |2 * speed f z (v z)| = 2 * speed f z (v z) :=
    abs_of_nonneg (mul_nonneg (by norm_num) (speed_nonneg ..))
  have hr' : r + (∫ z in t, speed f z (v z) ^ 2) < ∫ z in t, speed f z (w z) := by
    refine (add_lt_add_of_lt_of_le hr le_rfl).trans_eq ?_
    rw [← integral_add fi fi]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only [w]
    rw [speed_smul, d]
    ring
  filter_upwards [h.beat_speed ht hts hw _ hr', h.bound] with j hj hu
  have mj := h.plate.velocity_two hu hv
  have fj := mj.integrable_sq.mono_measure (Measure.restrict_mono hts le_rfl)
  have fd := (mj.sub mf).integrable_sq.mono_measure (Measure.restrict_mono hts le_rfl)
  apply lt_of_add_lt_add_right
  refine hj.trans_eq ?_
  erw [← integral_sub fj fd, ← integral_add (fj.sub fd) fi]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only [w, Pi.sub_apply]
  rw [speed_smul, d]
  ring

lemma beat_sq (h : FaceConvergence l L s u f) (ht : MeasurableSet t) (hts : t ⊆ s)
    (hv : MemLp v 2 (volume.restrict s)) :
    Beat l (∫ z in t, speed f z (v z) ^ 2) (fun j => ∫ z in t, speed (u j) z (v z) ^ 2) :=
  fun r hr => (h.sharp ht hts hv r hr).mono fun _ hj =>
    hj.trans_le (sub_le_self _ (integral_nonneg fun _ => sq_nonneg _))

lemma velocity_tendsto (h : FaceConvergence l L s u f)
    (hv : MemLp v 2 (volume.restrict s))
    (ht : Tendsto (fun j => ∫ z in s, speed (u j) z (v z) ^ 2)
      l (𝓝 (∫ z in s, speed f z (v z) ^ 2))) :
    Tendsto (fun j => ∫ z in s, (speed (u j) z (v z) - speed f z (v z)) ^ 2) l (𝓝 0) := by
  refine Beat.split ?_ (h.sharp h.plate.measurableSet Subset.rfl hv) ?_
  · exact fun _ hr => Eventually.of_forall fun _ =>
      hr.trans_le (integral_nonneg fun _ => sq_nonneg _)
  · simpa only [add_sub_cancel, zero_add] using ht

end FaceConvergence

/-! ## Energy

We write energy as a sum of square-speed integrals in *four*
directions. This redundancy will make it easy to exploit equality.
-/

def ray (g : ℂ → Op) (i : Fin 4) (z : ℂ) : ℂ :=
  √(|(g z).det| / 6) • (g z).inverse (![1, Complex.I, 1 + Complex.I, 1 - Complex.I] i)

omit [Space X] in
lemma dirichlet_rays (g : ℂ → Op) (f : ℂ → X) (z : ℂ) :
    dirichlet g f z = ∑ i, speed f z (ray g i z) ^ 2 := by
  unfold dirichlet dens ray
  simp only [speed_smul, mul_pow, sq_abs, Real.sq_sqrt (by positivity : 0 ≤ |(g z).det| / 6),
    speed_sq]
  rw [← Finset.mul_sum]
  rw [Fin.sum_univ_four]
  change _ = _ * (quad _ ((g z).inverse 1) + quad _ ((g z).inverse Complex.I) +
    quad _ ((g z).inverse (1 + Complex.I)) + quad _ ((g z).inverse (1 - Complex.I)))
  simp only [map_add, map_sub, quad, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right]
  ring

variable {g : ℂ → Op}

lemma Frame.ray_continuous (hg : Frame g s) (i : Fin 4) : ContinuousOn (ray g i) s := by
  intro z hz
  have h := hg.continuousOn z hz
  have hinv := (Op.continuousAt_inverse (hg.det_ne _ hz)).comp_continuousWithinAt h
  have hd := (ContinuousLinearMap.continuous_det.abs.comp_continuousOn hg.continuousOn) z hz
  exact ((hd.div_const 6).sqrt).smul
    (hinv.clm_apply continuousWithinAt_const)

lemma Frame.ray_mem (hg : Frame g s) (hs : Plate s) (i : Fin 4) :
    MemLp (ray g i) 2 (volume.restrict s) :=
  (memLp_two_iff_integrable_sq_norm
    ((hg.ray_continuous i).aestronglyMeasurable hs.measurableSet)).mpr
    (((hg.ray_continuous i).norm.pow 2).integrableOn_compact hs.compact)

lemma Plate.energy_rays (hs : Plate s) (hg : Frame g s) (hf : LipschitzOnWith L f s)
    (hts : t ⊆ s) :
    energy g f t = ∑ i, ∫ z in t, speed f z (ray g i z) ^ 2 := by
  unfold energy
  simp_rw [dirichlet_rays]
  exact integral_finsetSum _ fun i _ =>
    (hs.velocity_two hf (hg.ray_mem hs i)).integrable_sq.mono_measure
      (Measure.restrict_mono hts le_rfl)

namespace FaceConvergence

variable [l.NeBot]

lemma beat_energy (h : FaceConvergence l L s u f) (hg : Frame g s) (ht : MeasurableSet t)
    (hts : t ⊆ s) :
    Beat l (energy g f t) (fun j => energy g (u j) t) :=
  (Beat.sum Finset.univ fun i => h.beat_sq ht hts (hg.ray_mem h.plate i)).congr
    (h.plate.energy_rays hg h.lip hts).symm
    (h.bound.mono fun _ hu => (h.plate.energy_rays hg hu hts).symm)

lemma ray_tendsto (h : FaceConvergence l L s u f) (hg : Frame g s)
    (he : Tendsto (fun j => energy g (u j) s) l (𝓝 (energy g f s))) (i : Fin 4) :
    Tendsto (fun j => ∫ z in s,
      (speed (u j) z (ray g i z) - speed f z (ray g i z)) ^ 2) l (𝓝 0) := by
  apply h.velocity_tendsto (hg.ray_mem h.plate i)
  refine Beat.split_sum (fun i =>
    h.beat_sq h.plate.measurableSet Subset.rfl (hg.ray_mem h.plate i)) ?_ (Finset.mem_univ i)
  rw [← h.plate.energy_rays hg h.lip Subset.rfl]
  exact he.congr' (h.bound.mono fun _ hu => h.plate.energy_rays hg hu Subset.rfl)

end FaceConvergence

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity

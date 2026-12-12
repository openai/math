module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.CostBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.FluxUniqueness

/-!
# EmbeddingLaw-scale precision

Shield and flux tools en route to the gauge and local
minimality results (§C.9 of *Arithmetic estimates*).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

universe u

variable {S : Type} [MetricSpace S] [ChartedSpace ℂ S]
variable {A : ℝ}

theorem dripping_size (ha : 0 < A) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ d in drip S A, halo A d.h (tiny d.h) ≤ r := by
  have t := fine_small.const_mul A
  rw [mul_zero] at t
  filter_upwards [dripping.eventually (t.eventually (ge_mem_nhds hr))]
    with d e using (halo_le ha d.n.pos d.n.rel).trans e

theorem Drop.width (d : Drop S A) (i : d.ι) : Width d.P i widening :=
  d.n.legal.width widening_pos i

/-- The aggregate flux tolerance for speed bound D. -/
def Drop.accent (d : Drop S A) (D : ℝ) : ℝ :=
  (2 * Real.pi * D * 4 / widening) * (Nat.card d.ι * d.h ^ 3)

theorem accent_small (ht : Tape S) (ha : 0 < A) {D : ℝ} (hd : 0 ≤ D) :
    Tendsto (fun d => ENNReal.ofReal (Drop.accent d D)) (drip S A) (𝓝 0) := by
  have hw := widening_pos
  have c : 0 ≤ 2 * Real.pi * D * 4 / widening := by positivity
  have p : Tendsto (fun d => Drop.accent d D) (drip S A) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [dripping.eventually (dust ht ha c he)] with d bound
    have hh := d.n.pos
    have h : 0 ≤ d.accent D := by unfold Drop.accent; positivity
    rw [Real.dist_0_eq_abs, abs_of_nonneg h]
    exact bound d.n.toNet
  simpa using ENNReal.tendsto_ofReal p

theorem Drop.accent_sum (d : Drop S A) {f : d.ι → ℝ} {s D : ℝ}
    (h : ∀ i, |f i| ≤ 2 * Real.pi * (s * D) * (4 * d.h ^ 3) / widening) :
    |∑' i, f i| ≤ s * d.accent D := by
  have le : |∑' i, f i| ≤ ∑' i, |f i| := by
    let := Fintype.ofFinite d.ι
    simp only [tsum_fintype]
    exact Finset.abs_sum_le_sum_abs ..
  exact le.trans ((sum_le_card h).trans_eq (by unfold accent; ring))

/-- Local shield bound as a property of d. The test on disks only needs
testing where they intersect the region of comparison. -/
def Drop.Rings.{v} (d : Drop S A) (M R : ℝ) : Prop :=
  ∀ {x : S} {Y : Type v} [MetricSpace Y] [WSpace Y]
    {u v : S → Y},
    let s := closedBall x R
    ContinuousOn u s → ContinuousOn v s →
    WeakHarmonic u (s ∩ ocean d.P) → WeakHarmonic v (s ∩ ocean d.P) →
    (∀ y ∈ s, dist (u y) (v y) ≤ M) →
    (∀ i, ∀ y ∈ s, y ∈ (d.P i).disk → dist (u y) (v y) ≤ d.h ^ 3) →
    dist (u x) (v x) ≤ 2 * d.h ^ 3

variable [CompactSpace S]

theorem dripping_rings (ht : Tape S) (ha : 0 < A)
    {M : ℝ} (hm : 0 ≤ M) {R : ℝ} (hr : 0 < R) :
    ∀ᶠ d in drip S A, Drop.Rings.{u} d M R := by
  filter_upwards [dripping.eventually (shield ht ha 1 hm hr 3)]
    with d sh x Y _ _ u v s cu cv hu hv high low
  rw [two_mul]
  refine sh _ (tiny_log _).le _ d.P d.n x (pow_nonneg d.n.pos.le _)
    (fun y hy => (cu y hy).dist (cv y hy)) (hu.sh_dist hv) high ?_ low
  intro y hy off
  obtain ⟨i, hi⟩ := not_forall_not.mp (mt mem_ocean.mpr fun h => off ⟨hy, h⟩)
  exact low i y hy hi

theorem dripping_loaded : ∀ᶠ d in drip S A, Loaded d.P :=
  (dripping.eventually (fine_loaded A)).mono fun d h => h d.n.toNet

/-! Local boundedness needs no rate. -/

omit [ChartedSpace ℂ S] in
theorem bound_pair {X : Type*} [MetricSpace X]
    {f g : S → X} (hf : Continuous f) (hg : Continuous g) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ x y, dist (f x) (f y) ≤ D ∧ dist (g x) (f y) ≤ D := by
  let K := range f ∪ range g
  have b : Bornology.IsBounded K :=
    ((isCompact_range hf).union (isCompact_range hg)).isBounded
  exact ⟨_, diam_nonneg, fun x y => ⟨
    dist_le_diam_of_mem b (.inl (mem_range_self _)) (.inl (mem_range_self _)),
    dist_le_diam_of_mem b (.inr (mem_range_self _)) (.inl (mem_range_self _))⟩⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery

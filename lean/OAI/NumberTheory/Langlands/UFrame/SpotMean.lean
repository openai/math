module

public import OAI.NumberTheory.Langlands.UFrame.SpotSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Passing estimates from spots to limits of integrals

`U.mean μ f` is the limit (not mass-normalized). Monotonicity follows from spot estimates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.UFrame

open MeasureTheory Filter
open scoped Topology NNReal

variable {I : Type*} {U : UFrame I}
variable {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}

theorem Thick.real_bound (h : U.Thick μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in U.f, (μ i).real Set.univ ≤ C := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, c.coe_nonneg, hc.mono fun i hi => ?_⟩
  simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.coe_ne_top hi

theorem Thick.finite (h : U.Thick μ) : ∀ᶠ i in U.f, IsFiniteMeasure (μ i) := by
  obtain ⟨c, hc⟩ := h
  exact hc.mono fun _ hi => ⟨hi.trans_lt ENNReal.coe_lt_top⟩

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Limit of integrals of bounded fields. -/
def mean (U : UFrame I) (μ : ∀ i, Measure (Ω i)) (f : ∀ i, Ω i → E) :=
  limUnder U.f (fun i => ∫ x, f i x ∂μ i)

variable {f g : ∀ i, Ω i → E}

theorem mean_eq {x : E} (h : Tendsto (fun i => ∫ y, f i y ∂μ i) U.f (𝓝 x)) :
    U.mean μ f = x :=
  h.limUnder_eq

omit [NormedSpace ℝ E] in
theorem Tame.integrable (hf : U.Tame μ f) (hm : U.Thick μ) : ∀ᶠ i in U.f, Integrable (f i) (μ i) := by
  obtain ⟨c, hc⟩ := hf.bound
  filter_upwards [hc, hf.meas, hm.finite] with i hi hj hk
  exact (integrable_const c).mono' hj hi

variable [ProperSpace E]

theorem Tame.tendsto_mean (hf : U.Tame μ f) (hm : U.Thick μ) :
    Tendsto (fun i => ∫ y, f i y ∂μ i) U.f (𝓝 (U.mean μ f)) := by
  obtain ⟨c, hc⟩ := hf.bound
  obtain ⟨d, -, hd⟩ := hm.real_bound
  have hb : ∀ᶠ i in U.f, ∫ y, f i y ∂μ i ∈ Metric.closedBall 0 (|c| * d) := by
    filter_upwards [hc, hd, hm.finite] with i hi hj hk
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_integral_le_of_norm_le_const hi).trans (mul_le_mul (le_abs_self _) hj
      measureReal_nonneg (abs_nonneg _))
  obtain ⟨x, -, hx⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds'
    (U.ultra.map (fun i => ∫ y, f i y ∂μ i)) hb
  rw [mean_eq hx]
  exact hx

theorem Tame.mean_add (hf : U.Tame μ f) (hg : U.Tame μ g) (hm : U.Thick μ) :
    U.mean μ (fun i y => f i y + g i y) = U.mean μ f + U.mean μ g := by
  apply mean_eq
  apply ((hf.tendsto_mean hm).add (hg.tendsto_mean hm)).congr'
  filter_upwards [hf.integrable hm, hg.integrable hm] with _ hi hj using (integral_add hi hj).symm

theorem Tame.mean_sub (hf : U.Tame μ f) (hg : U.Tame μ g) (hm : U.Thick μ) :
    U.mean μ (fun i y => f i y - g i y) = U.mean μ f - U.mean μ g := by
  apply mean_eq
  apply ((hf.tendsto_mean hm).sub (hg.tendsto_mean hm)).congr'
  filter_upwards [hf.integrable hm, hg.integrable hm] with _ hi hj using (integral_sub hi hj).symm

theorem Tame.mean_sum (hm : U.Thick μ) {ι : Type*} {x : ι → ∀ i, Ω i → E}
    (s : Finset ι) (h : ∀ j ∈ s, U.Tame μ (x j)) :
    U.mean μ (fun i y => ∑ j ∈ s, x j i y) = ∑ j ∈ s, U.mean μ (x j) := by
  apply mean_eq
  apply (tendsto_finsetSum s fun j hj => (h j hj).tendsto_mean hm).congr'
  have hi : ∀ᶠ i in U.f, ∀ j ∈ s, Integrable (x j i) (μ i) :=
    (eventually_all_finset s).mpr fun j hj => (h j hj).integrable hm
  filter_upwards [hi] with _ hj using (integral_finsetSum s hj).symm

theorem Tame.mean_smul (hf : U.Tame μ f) (hm : U.Thick μ) (c : ℝ) :
    U.mean μ (fun i y => c • f i y) = c • U.mean μ f := by
  apply mean_eq
  simp_rw [integral_smul]
  exact tendsto_const_nhds.smul (hf.tendsto_mean hm)

end

theorem Tame.mean_nonneg {f : ∀ i, Ω i → ℝ} (hf : U.Tame μ f) (hm : U.Thick μ)
    (h : ∀ w : U.Spot μ, 0 ≤ w.eval f) : 0 ≤ U.mean μ f := by
  obtain ⟨c, hc⟩ := hf.bound
  obtain ⟨d, -, hd⟩ := hm.real_bound
  suffices ∀ ε > 0, d * (-ε) ≤ U.mean μ f by
    have hh : Tendsto (fun ε => d * (-ε)) (𝓝[>] (0:ℝ)) (𝓝 (d * (-0))) :=
      (continuous_const.mul continuous_id'.neg).continuousWithinAt
    simpa using le_of_tendsto hh (eventually_nhdsWithin_of_forall this)
  intro ε he
  let bad := fun i => toMeasurable (μ i) {x | ¬ -ε < f i x}
  have hs : Tendsto (fun i => μ i {x | ¬ -ε < f i x}) U.f (𝓝 0) := by
    apply (eventually_tail (P := fun z => -ε < f z.1 z.2)).mp
    apply tail_iff_spot.mpr
    intro w
    exact (hf.tendsto w).eventually (lt_mem_nhds ((neg_neg_of_pos he).trans_le (h w)))
  have hs' : Tendsto (fun i => (μ i).real (bad i)) U.f (𝓝 0) := by
    simp only [measureReal_def, bad, measure_toMeasurable]
    simpa only [ENNReal.toReal_zero, Function.comp_def] using (ENNReal.tendsto_toReal (by simp)).comp hs
  rw [← add_zero (d * _), ← zero_mul (-c)]
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.add (hs'.mul_const _)) (hf.tendsto_mean hm)
  filter_upwards [hc, hd, hm.finite, hf.integrable hm] with i hi hj hk hl
  have hb : MeasurableSet (bad i) := measurableSet_toMeasurable ..
  have e₁ : Integrable (fun _ => -ε) (μ i) := integrable_const _
  have e₂ := (integrable_const (μ := μ i) (-c)).indicator hb
  calc
    _ ≤ (μ i).real Set.univ * (-ε) + (μ i).real (bad i) * (-c) :=
      add_le_add_left (mul_le_mul_of_nonpos_right hj (by simpa using he.le)) _
    _ = ∫ y, -ε + (bad i).indicator (fun _ => -c) y ∂μ i := by
      rw [integral_add e₁ e₂, integral_const, integral_indicator_const _ hb, smul_eq_mul,
        smul_eq_mul]
    _ ≤ _ := by
      apply integral_mono_ae (e₁.add e₂) hl
      filter_upwards [hi] with y hy
      change -ε + (bad i).indicator (fun _ => -c) y ≤ _
      by_cases hy' : y ∈ bad i
      · rw [Set.indicator_of_mem hy']
        exact (add_le_of_nonpos_left (by simpa using he.le)).trans (abs_le.mp hy).1
      · rw [Set.indicator_of_notMem hy', add_zero]
        by_contra! hh
        exact hy' (subset_toMeasurable _ _ hh.not_gt)

theorem Tame.mean_mono {f g : ∀ i, Ω i → ℝ} (hf : U.Tame μ f) (hg : U.Tame μ g)
    (hm : U.Thick μ) (h : ∀ w : U.Spot μ, w.eval f ≤ w.eval g) : U.mean μ f ≤ U.mean μ g := by
  rw [← sub_nonneg, ← hg.mean_sub hf hm]
  apply (hg.sub hf).mean_nonneg hm
  intro w
  rw [w.eval_eq ((hg.tendsto w).sub (hf.tendsto w))]
  exact sub_nonneg.mpr (h w)

/-!
## Countable interpolation on spots

A countable system of lower and upper bounds that is consistent on spots can be interpolated.
We do this pointwise: each new lower bound participates only after being clipped to respect
all prior upper bounds.
-/

lemma Tame.exists_meas {g : ∀ i, Ω i → ℝ} (hg : U.Tame μ g) :
    ∃ f, U.Tame μ f ∧ (∀ i, AEMeasurable (f i) (μ i)) ∧
      ∀ w : U.Spot μ, Tendsto (fun z : Sigma Ω => f z.1 z.2) w.f (𝓝 (w.eval g)) := by
  classical
  let f i := if AEMeasurable (g i) (μ i) then g i else 0
  have he : ∀ᶠ i in U.f, g i = f i :=
    hg.meas.mono fun _ hi => (ite_eq_left hi.aemeasurable).symm
  refine ⟨f, hg.congr (he.mono fun _ h => Eventually.of_forall (congrFun h)), ?_, fun w => ?_⟩
  · intro i; dsimp [f]; split; assumption; exact aemeasurable_const
  · exact (hg.tendsto w).congr' ((w.fst.eventually he).mono fun _ h => congrFun h _)

theorem Tame.interpolate {lo hi : ℕ → ∀ i, Ω i → ℝ}
    (hl : ∀ n, U.Tame μ (lo n)) (hr : ∀ n, U.Tame μ (hi n))
    (h : ∀ (w : U.Spot μ) i j, w.eval (lo i) ≤ w.eval (hi j)) :
    ∃ x, U.Tame μ x ∧ ∀ (w : U.Spot μ) i, w.eval x ∈ Set.Icc (w.eval (lo i)) (w.eval (hi i)) := by
  choose L tL mL lL using fun n => (hl n).exists_meas
  choose R tR mR lR using fun n => (hr n).exists_meas
  let f n i y := min (L n i y) (⨅ j : Fin (n+1), R j i y)
  let x i y := ⨆ n, f n i y
  have prev (n j i y) (hjn : j ≤ n) : f n i y ≤ R j i y :=
    le_trans (min_le_right ..) (ciInf_le (Set.finite_range _).bddBelow
      (⟨j, Nat.lt_succ_of_le hjn⟩ : Fin (n+1)))
  have below (n i y) : f n i y ≤ x i y :=
    le_ciSup (f := fun k => f k i y)
      ⟨R 0 i y, Set.forall_mem_range.mpr fun _ => prev _ _ i y (Nat.zero_le _)⟩ n
  have ht : U.Tame μ x := by
    obtain ⟨c, hc⟩ := (tL 0).bound
    obtain ⟨d, hd⟩ := (tR 0).bound
    refine of_bound ?_ (max c d) ?_
    · refine Eventually.of_forall fun i => (AEMeasurable.iSup fun n => ?_).aestronglyMeasurable
      exact (mL n i).min (AEMeasurable.iInf fun j => mR j i)
    · filter_upwards [hc, hd] with i hi hj
      filter_upwards [hi, hj] with y hy hz
      have hc' := abs_le.mp (show ‖L 0 i y‖ ≤ max c d from hy.trans (le_max_left ..))
      have hd' := abs_le.mp (show ‖R 0 i y‖ ≤ max c d from hz.trans (le_max_right ..))
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · refine le_trans (le_min hc'.1 (le_ciInf fun j => ?_)) (below 0 i y)
        simpa using hd'.1
      · exact le_trans (ciSup_le fun n => prev n 0 i y (Nat.zero_le _)) hd'.2
  refine ⟨x, ht, fun w n => ⟨?_, ?_⟩⟩
  · apply le_of_forall_lt_imp_le_of_dense
    intro a ha
    apply ge_of_tendsto (ht.tendsto w)
    have hJ : ∀ᶠ z in w.f, ∀ j : Fin (n+1), a < R j z.1 z.2 :=
      eventually_all.mpr fun j => (lR j w).eventually (lt_mem_nhds (ha.trans_le (h w n j)))
    filter_upwards [hJ, (lL n w).eventually (lt_mem_nhds ha)] with z hz hz'
    exact le_trans (le_min hz'.le (le_ciInf fun j => (hz j).le)) (below n _ _)
  · apply le_of_forall_gt_imp_ge_of_dense
    intro a ha
    apply le_of_tendsto (ht.tendsto w)
    have hJ : ∀ᶠ z in w.f, ∀ j : Fin n, L j z.1 z.2 < a :=
      eventually_all.mpr fun j => (lL j w).eventually (gt_mem_nhds ((h w j n).trans_lt ha))
    filter_upwards [hJ, (lR n w).eventually (gt_mem_nhds ha)] with z hz hz'
    apply ciSup_le
    intro j
    rcases lt_or_ge j n with hj | hj
    · exact le_trans (min_le_left ..) (hz ⟨j, hj⟩).le
    · exact (prev _ _ _ _ hj).trans hz'.le

end OAI.NumberTheory.Langlands.UFrame

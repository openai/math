module
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Rays
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Interpolation

/-!
# W center and Busemann
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.CAT

open Filter
open scoped unitInterval Topology NNReal

open MeasureTheory

variable {X : Type*} [MetricSpace X] [WSpace X]

theorem Ray.bus_wCenter (r : Ray X) (u : C(Circle, X)) :
    r.bus (wCenter u) ≤ ∫ z, r.bus (u z) ∂circleMeasure := by
  let f (t : ℝ≥0) (z : Circle) := r.speed * (dist (u z) (r t) - t*r.speed)
  have h : Tendsto (fun t => ∫ z, f t z ∂circleMeasure) atTop
      (𝓝 (∫ z, r.bus (u z) ∂circleMeasure)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => r.speed * dist (u z) (r 0))
    · exact Eventually.of_forall fun t => (show Continuous (f t) by unfold f; fun_prop).aestronglyMeasurable
    · refine Eventually.of_forall fun t => Eventually.of_forall fun z => ?_
      unfold f
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg r.speed_nonneg, ← r.dist_zero t]
      exact mul_le_mul_of_nonneg_left (abs_dist_sub_le _ _ _) r.speed_nonneg
    · exact loop_integrable (by fun_prop)
    · exact Eventually.of_forall fun _ => r.tendsto_bus _
  refine le_of_tendsto_of_tendsto' (r.tendsto_bus _) h fun t => ?_
  unfold f
  rw [integral_const_mul, integral_sub, integral_const]
  · simpa using mul_le_mul_of_nonneg_left
      (sub_le_sub (wCenter_dist_le u (r t)) (le_refl (t*r.speed))) r.speed_nonneg
  · exact loop_integrable (by fun_prop)
  · exact integrable_const _

namespace Line
variable (l : Line X)

private theorem parallel_data {u : C(Circle, X)} (hu : ∀ z, u z ∈ l.parallel) :
    wCenter u ∈ l.parallel ∧
    l.pos.bus (wCenter u) = ∫ z, l.pos.bus (u z) ∂circleMeasure := by
  have h₁ := l.pos.bus_wCenter u
  have h₂ := l.neg.bus_wCenter u
  have h₃ := l.bus_add_nonneg (wCenter u)
  have h₄ : (∫ z, l.pos.bus (u z) ∂circleMeasure) + (∫ z, l.neg.bus (u z) ∂circleMeasure) = 0 := by
    rw [← integral_add]
    · have h : ∀ z, l.pos.bus (u z) + l.neg.bus (u z) = 0 := hu
      simp_rw [h]
      simp
    · exact loop_integrable (by fun_prop)
    · exact loop_integrable (by fun_prop)
  simp only [parallel, Set.mem_ofPred_eq]
  constructor <;> linarith

theorem wClosed_parallel : WClosed l.parallel :=
  fun _ hu => (l.parallel_data hu).1

theorem bus_wCenter {u : C(Circle, X)} (hu : ∀ z, u z ∈ l.parallel) :
    l.pos.bus (wCenter u) = ∫ z, l.pos.bus (u z) ∂circleMeasure :=
  (l.parallel_data hu).2

variable [Space X] [CompleteSpace X]

private theorem shiftCenter_nonneg {u v : C(Circle, X)} (hu : ∀ z, u z ∈ l.parallel)
    {t : Circle → ℝ} (ht : Continuous t) (ht0 : ∀ z, 0 ≤ t z) (hv : ∀ z, v z = l.shift (t z) (u z)) :
    wCenter v = l.shift (∫ z, t z ∂circleMeasure) (wCenter u) := by
  let s : ℝ≥0 := ⟨∫ z, t z ∂circleMeasure, integral_nonneg ht0⟩
  change wCenter v = l.shift s (wCenter u)
  rw [shift_pos]
  apply Ray.eq_flow
  · refine (dist_wCenter_le _ _).trans ?_
    simp only [hv, dist_shift, abs_of_nonneg (ht0 _), integral_mul_const]
    exact le_rfl
  · rw [bus_wCenter l hu]
    refine (l.pos.bus_wCenter v).trans ?_
    simp only [hv, l.bus_shift (hu _)]
    rw [integral_sub, integral_mul_const]
    · exact le_rfl
    · exact loop_integrable (by fun_prop)
    · exact loop_integrable (by fun_prop)

/-- Parallel-translation formula with varying shift. -/
theorem shift_wCenter {u v : C(Circle, X)} (hu : ∀ z, u z ∈ l.parallel)
    {t : Circle → ℝ} (ht : Continuous t) (hv : ∀ z, v z = l.shift (t z) (u z)) :
    wCenter v = l.shift (∫ z, t z ∂circleMeasure) (wCenter u) := by
  obtain ⟨b,hb⟩ := (isCompact_range ht).bddBelow
  let d := max 0 (-b)
  have d0 : 0 ≤ d := le_max_left _ _
  have pos (z) : 0 ≤ t z + d := by
    have hz : b ≤ t z := hb (Set.mem_range_self z)
    linarith [show -b ≤ d from le_max_right _ _]
  have hv' (z) : v z ∈ l.parallel := by rw [hv]; exact l.shift_mem (hu z) _
  let w : C(Circle, X) := ⟨fun z => l.shift d (v z), by fun_prop⟩
  have hw (z) : w z = l.shift (t z+d) (u z) := by
    rw [l.shift_add (hu z), ← hv]
    rfl
  have h₁ : wCenter w = l.shift d (wCenter v) := by
    simpa using l.shiftCenter_nonneg (v:=w) hv' continuous_const (fun _ => d0) (fun _ => rfl)
  have h₂ := l.shiftCenter_nonneg (t := fun z => t z + d) hu (ht.add continuous_const) pos hw
  rw [integral_add (loop_integrable ht) (integrable_const _)] at h₂
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h₂
  have h := congrArg (l.shift (-d)) (h₁.symm.trans h₂)
  rwa [← l.shift_add (l.wClosed_parallel v hv'), ← l.shift_add (l.wClosed_parallel u hu),
       add_neg_cancel, shift_zero, add_assoc, add_neg_cancel, add_zero] at h

theorem wMap_shift (h : ∀ x, x ∈ l.parallel) (s : ℝ) : WMap (l.shift s) where
  continuous := (l.lipschitz_shift s).continuous
  map u v h' := by
    simpa using (l.shift_wCenter (u := u) (v := v) (fun _ => h _)
      (t := fun _ => s) continuous_const (fun z => (h' z).symm)).symm

end Line

module

public import OAI.NumberTheory.Transcendence.Schanuel.Window.DFT
public import OAI.Analysis.Harmonic.CircleMeasure

/-!
# Sample averages
-/

@[expose] public noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Window
open MeasureTheory Filter Topology

variable {f : Circle → ℝ}

/-- Error controlled by oscillation at scale 8/n. -/
lemma sample_mean_dist_le (hf : Continuous f) {n : ℕ} (hn : 0 < n) {ε : ℝ}
    (h : ∀ x y : Circle, dist x y ≤ 8/n → dist (f x) (f y) ≤ ε) :
    dist ((∑ i : Fin n, f (sample i))/n) (∫ z, f z ∂circleMeasure) ≤ ε := by
  have hn' : 0 < (n:ℝ) := by positivity
  have : NeZero n := ⟨hn.ne'⟩
  let a := (∑ i : Fin n, f (sample i))/n
  let g z := (∑ i : Fin n, f (sample i * z))/n
  have hi (p : Circle → ℝ) (hp : Continuous p) : Integrable p circleMeasure :=
    hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : (∫ z, (a - g z) ∂circleMeasure) = a - ∫ z, f z ∂circleMeasure := by
    rw [integral_sub (integrable_const _) (hi _ (by unfold g; fun_prop)), integral_const]
    unfold g
    rw [integral_div, integral_finsetSum _ (fun i _ => hi _ (by fun_prop))]
    simp [integral_mul_left_eq_self, hn.ne']
  rw [dist_eq_norm, ← e]
  simpa using (norm_integral_le_of_norm_le_const (μ := circleMeasure) (C := ε)
    (Eventually.of_forall fun z => show ‖a - g z‖ ≤ ε from by
      obtain ⟨j,hj⟩ := sample_net hn z
      have ea : a = (∑ i : Fin n, f (sample i * sample j))/n := by
        simp_rw [← sample_add]
        exact congrArg (· / _) (Equiv.sum_comp (Equiv.addRight j) (fun i => f (sample i))).symm
      dsimp only [g]
      rw [ea, ← sub_div, norm_div, Real.norm_of_nonneg hn'.le,
        div_le_iff₀ hn', ← dist_eq_norm]
      refine (dist_sum_sum_le ..).trans <|
        (Finset.sum_le_sum (g := fun _ => ε) (fun i _ => h _ _ (by simpa [rot_dist]))).trans ?_
      simp [mul_comm]))

lemma sample_mean (hf : Continuous f) :
    Tendsto (fun n : ℕ => (∑ i : Fin n, f (sample i))/n) atTop
      (𝓝 (∫ z, f z ∂circleMeasure)) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hf) (ε/2) (by positivity)
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (8:ℝ)).eventually (gt_mem_nhds hδ)]
    with n hn h
  exact (sample_mean_dist_le hf hn (fun _ _ he => (hu (he.trans_lt h)).le)).trans_lt
    (half_lt_self hε)

/-- Same estimate uniformly in the grid rotation. -/
lemma sample_mean_rot_dist_le (hf : Continuous f) {n : ℕ} (hn : 0 < n) {ε : ℝ}
    (h : ∀ x y : Circle, dist x y ≤ 8/n → dist (f x) (f y) ≤ ε) (w : Circle) :
    dist ((∑ i : Fin n, f (w * sample i))/n) (∫ z, f z ∂circleMeasure) ≤ ε := by
  rw [← integral_mul_left_eq_self f w]
  exact sample_mean_dist_le (f := fun z => f (w * z)) (by fun_prop) hn
    (fun _ _ he => h _ _ (by rwa [rot_dist]))

end OAI.NumberTheory.Transcendence.Schanuel.Window

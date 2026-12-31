module

public import OAI.NumberTheory.Langlands.Tilt.PerfectoidCore
public import OAI.ArithmeticGeometry.Langlands.PadicAlg.Binomial

/-!
# Coordinatewise promotion of approximate compatible sequences
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Tilt

open Filter Topology ArithmeticGeometry.Langlands.PadicAlg

variable {p : ℕ} [Fact p.Prime]
variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
  [IsUltrametricDist A] [NormOneClass A]
variable {r : ℕ → ℝ} {u : ℕ → A} {x : Tilt p A}

omit [Fact p.Prime] in
private lemma pow_pow (hr : ∀ n, r (n+1) ^ p = r n) (n k : ℕ) :
    r (n+k) ^ p ^ k = r n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_mul, ← Nat.add_assoc, hr, ih]

public lemma estimate_of_approx (hr : ∀ n, r (n+1) ^ p = r n)
    (hu : ∀ n, ‖u n‖ ≤ r n)
    (hx : ∀ n, ‖x.val n - u n‖ ≤ (p : ℝ)⁻¹ * r n)
    (n k : ℕ) :
    ‖x.val n - u (n+k) ^ p ^ k‖ ≤ (p : ℝ)⁻¹ ^ (k+1) * r n := by
  have h := norm_pow_pow_sub_le p k (hu (n+k)) (hx (n+k))
  rwa [val_pow_p_pow, pow_pow hr] at h

private lemma decay (p : ℕ) [Fact p.Prime] (R : ℝ) :
    Tendsto (fun k : ℕ => (p : ℝ)⁻¹^(k+1) * R) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos_real p).le (pinv_lt_one p)
  simpa [pow_succ] using (h.mul_const (p : ℝ)⁻¹).mul_const R

public lemma tendsto_of_approx (hr : ∀ n, r (n+1) ^ p = r n)
    (hu : ∀ n, ‖u n‖ ≤ r n)
    (hx : ∀ n, ‖x.val n - u n‖ ≤ (p : ℝ)⁻¹ * r n)
    (n : ℕ) :
    Tendsto (fun k => u (n+k) ^ p ^ k) atTop (𝓝 (x.val n)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) (decay p (r n))
  rw [dist_comm, dist_eq_norm]
  exact estimate_of_approx hr hu hx n k

private lemma exists_lim {X : Type*} [MetricSpace X] [IsUltrametricDist X] [CompleteSpace X]
    {v : ℕ → X} {d : ℕ → ℝ} (hd : Antitone d) (hd0 : Tendsto d atTop (𝓝 0))
    (h : ∀ k, dist (v (k+1)) (v k) ≤ d k) :
    ∃ x, Tendsto v atTop (𝓝 x) ∧ dist x (v 0) ≤ d 0 := by
  have H {k l : ℕ} (hkl : k ≤ l) : dist (v l) (v k) ≤ d k := by
    induction l, hkl using Nat.le_induction with
    | base => rw [dist_self]; exact dist_nonneg.trans (h k)
    | succ l hkl ih =>
      exact (dist_triangle_max _ _ _).trans (max_le ((h l).trans (hd hkl)) ih)
  have hC : CauchySeq v := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨k, hk⟩ := (hd0.eventually (gt_mem_nhds hε)).exists
    exact ⟨k, fun l hkl => (H hkl).trans_lt hk⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hC
  exact ⟨x, hx, le_of_tendsto (hx.dist tendsto_const_nhds)
    (Eventually.of_forall fun _ => H (Nat.zero_le _))⟩

public lemma exists_approx [CompleteSpace A]
    (hr : ∀ n, r (n+1) ^ p = r n) (hu : ∀ n, ‖u n‖ ≤ r n)
    (he : ∀ n, ‖u (n+1)^p - u n‖ ≤ (p : ℝ)⁻¹ * r n) :
    ∃ z : Tilt p A, ∀ n, ‖z.val n - u n‖ ≤ (p : ℝ)⁻¹ * r n := by
  have h (n : ℕ) : ∃ a, Tendsto (fun k => u (n+k) ^ p ^ k) atTop (𝓝 a) ∧
      ‖a - u n‖ ≤ (p : ℝ)⁻¹ * r n := by
    refine (exists_lim (v := fun k => u (n+k) ^ p ^ k)
      ?_ (decay p (r n)) ?_).imp (fun a h => ⟨h.1, by simpa [dist_eq_norm] using h.2⟩)
    · intro i j hij
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (inv_pos_real p).le (pinv_lt_one p).le (Nat.succ_le_succ hij))
        ((norm_nonneg _).trans (hu n))
    · intro k
      rw [pow_succ', pow_mul, ← Nat.add_assoc, dist_eq_norm]
      have h := norm_pow_pow_sub_le p k (hu (n+k)) (he (n+k))
      rwa [pow_pow hr] at h
  choose a ha h0 using h
  refine ⟨⟨a, fun n => tendsto_nhds_unique ((ha (n+1)).pow p) ?_⟩, h0⟩
  simpa only [Function.comp_def, pow_succ, pow_mul, Nat.add_assoc, Nat.add_comm 1 _]
    using (ha n).comp (tendsto_add_atTop_nat 1)

end OAI.NumberTheory.Langlands.Tilt

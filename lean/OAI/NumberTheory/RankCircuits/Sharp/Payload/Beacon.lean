module

public import OAI.NumberTheory.RankCircuits.Sharp.Payload.Places
public import OAI.NumberTheory.RankCircuits.Sharp.Half
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload

open Real Module NumberField Filter Function

variable {K : Type} [Field K]


variable [NumberField K]

open scoped Topology

lemma beacon (v : Row K) (h W q : ℝ) :
    ∃ (w : ℝ) (u : 𝓞 K) (c : K),
      W ≤ w ∧ v u = exp (w+h) ∧ Half c ∧ c * u = 1 ∧ 2 ∣ u ∧
      (∀ σ : Arch K, row σ ≠ v → ‖σ u‖ ≤ exp (w-q)) := by
  obtain ⟨e, he⟩ := NumberField.Units.dirichletUnitTheorem.exists_unit K v
  let x : K := (e.val : K)
  have ne : x ≠ 0 := fun h => e.ne_zero (Subtype.ext h)
  have off (σ : Arch K) (hσ : row σ ≠ v) : ‖σ x‖ < 1 :=
    (log_neg_iff (InfinitePlace.pos_iff.mpr ne)).mp (he (row σ) hσ)
  have high : 1 ≤ v x := by
    by_contra! hh
    refine ne (tiny_zero e.val fun σ => ?_)
    by_cases hσ : row σ = v
    · rw [← hσ] at hh; exact hh
    exact off σ hσ
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (exp (W+h)) (show (1:ℝ) < 2 by norm_num)
  let f (n : ℕ) : 𝓞 K := 2^(k+1) * e.val^n
  have image n (σ : Arch K) : ‖σ (f n)‖ = 2^(k+1) * ‖σ x‖^n := by
    change ‖σ (2^(k+1) * x^n)‖ = _
    simp [map_ofNat]
  have far : ∀ᶠ n in atTop, ∀ σ : Arch K, row σ ≠ v → ‖σ (f n)‖ ≤ exp (W-q) := by
    refine eventually_all.mpr fun σ => eventually_all.mpr fun hσ => ?_
    have ht : Tendsto (fun n => ‖σ (f n)‖) atTop (𝓝 0) := by
      simpa [image] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (norm_nonneg _) (off σ hσ)).const_mul ((2:ℝ)^(k+1))
    exact ht.eventually (ge_mem_nhds (exp_pos _))
  obtain ⟨n, hn⟩ := far.exists
  have big : exp (W+h) ≤ v (f n) := by
    rw [← InfinitePlace.norm_embedding_eq, image, InfinitePlace.norm_embedding_eq]
    exact hk.le.trans ((pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ high)))
  let w := log (v (f n)) - h
  have hit : v (f n) = exp (w+h) := by
    rw [show w+h = log (v (f n)) by dsimp [w]; ring, exp_log ((exp_pos _).trans_le big)]
  rw [hit, exp_le_exp] at big
  let y : K := e⁻¹.val
  refine ⟨w, f n, 2⁻¹^(k+1) * y^n, by linarith, hit,
    (Half.inv_two.pow _).mul ((Half.integral _).pow _), ?_, ?_, ?_⟩
  · have hy : y * x = 1 := congrArg (fun u : 𝓞 K => (u : K)) e.inv_val
    change _ * (2^(k+1)*x^n) = _
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, hy, inv_mul_cancel₀ (by norm_num)]
    simp
  · exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  · exact fun σ hσ => (hn σ hσ).trans (exp_le_exp.mpr (by linarith))

end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload

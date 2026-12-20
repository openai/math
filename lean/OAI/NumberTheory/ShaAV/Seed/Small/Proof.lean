module

public import OAI.NumberTheory.ShaAV.Seed.Small.API
import OAI.NumberTheory.ShaAV.Seed.Small.Mixed
import OAI.NumberTheory.ShaAV.Seed.Small.Descent
import OAI.NumberTheory.ShaAV.Seed.Small.Ordinary

public section

open Real

namespace SAV.SeedSmall

theorem theory [MetricKit] : Theory where
  mixed_local X _ _ F _ d := mixed_local X F d
  small_span X _ _ F _ d := by
    obtain ⟨C,hC,hs⟩ := ordinary X d
    refine ⟨3*C, by positivity, ?_⟩
    intro n hn T hk K _ hK h0
    apply descend (hs _) hk hK h0
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have he : log ((n:ℝ)^2 + 2) ≤ 3 * log n := by
      have e : (n:ℝ)^2 + 2 ≤ (n:ℝ)^3 := by
        nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (sub_nonneg.mpr hn')]
      simpa using log_le_log (by positivity) e
    simp only [mul_one, Nat.cast_pow]
    linarith [mul_le_mul_of_nonneg_left he hC.le]

end SAV.SeedSmall

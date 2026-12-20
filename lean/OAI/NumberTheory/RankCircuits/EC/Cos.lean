module
public import OAI.NumberTheory.RankCircuits.EC.Hasse

/-! Hasse cosine form. -/

public section

namespace OAI.NumberTheory.RankCircuits.EC.Model.Good

theorem hasse_cos {E : Model} {p : Nat.Primes} (h : E.Good p) :
    2 * Real.sqrt p.val * Real.cos (E.θ p) = E.tr p := by
  have pos : 0 < 2 * Real.sqrt p.val :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (by exact_mod_cast p.prop.pos))
  have sq : (E.tr p : ℝ) ^ 2 ≤ (2 * Real.sqrt p.val) ^ 2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity),show (2:ℝ)^2 = 4 by norm_num]
    exact_mod_cast h.hasse
  have ab : |(E.tr p : ℝ)| ≤ 2 * Real.sqrt p.val :=
    (sq_le_sq.mp sq).trans (abs_of_pos pos).le
  rw [θ,Real.cos_arccos, mul_div_cancel₀ _ pos.ne']
  · rw [le_div_iff₀ pos,neg_one_mul]; exact (abs_le.mp ab).1
  · rw [div_le_one pos]; exact (abs_le.mp ab).2

end OAI.NumberTheory.RankCircuits.EC.Model.Good

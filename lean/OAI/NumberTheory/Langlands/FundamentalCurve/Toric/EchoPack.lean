module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Echo
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Shift.Feedback
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Shift.Funds
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Admit.AdmitBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSMetric
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Shot

/-!
# Echo from chime collision
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable [NeutralTensor R]
open Link BS

section
variable {Q : Reg R} (e f g : On A Q) (F : BS (B ⊗ᵣ A))

private lemma see_seq :
    (ending (e ≫ᵢ f)).see F = ((ending e).see F).mv (f.before B) := by
  simp only [ending, Shot.see]
  routing

private lemma d_seq :
    ((ending (e ≫ᵢ g)).see F).d ((ending (f ≫ᵢ g)).see F) =
      ((ending e).see F).d ((ending f).see F) := by
  rw [see_seq, see_seq, d_mv]

private lemma d_reps (n : ℕ) :
    ((ending (refl _)).see F).d ((ending (e.reps n)).see F) ≤
      n * ((ending (refl _)).see F).d ((ending e).see F) := by
  induction n with
  | zero => simp [reps]
  | succ n ih =>
    rw [reps, Nat.cast_succ, add_mul, one_mul, add_comm]
    apply (BS.triangle _ ((ending e).see F) _).trans
    apply add_le_add le_rfl
    simpa using (d_seq (refl _) (e.reps n) e F).trans_le ih

private lemma scale_tip (a : ℝ) :
    (ending e).see (F.scale a) = ((ending e).see F).scale a := by
  simp [Shot.scale_see, Shot.scale, ending]

end

theorem echo_of_collision [Excess R] (c : ChimeCollision R) : Echo R := by
  intro ι _ _ rel N P rep x Z W d w v _ T a ε k s g t h
  obtain ⟨B,F,i,j,u,ne,b⟩ := c h.bank x s g t
  have m : (F.scale a).mean = 0 := by rw [mean_scale F h.nonneg, u.mean g.legal, mul_zero]
  obtain ⟨z,l⟩ := h.admit k g.legal u
  refine ⟨i,j,ne,?_⟩
  intro n target δ wit
  refine (wit.transfer k (u.free.scale a) m z).trans (add_le_add l (add_le_add ?_ le_rfl))
  apply (d_reps ..).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [scale_tip, scale_tip, d_scale _ _ h.nonneg, div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ h.nonneg
  rw [d_comm, Chime.delta, ← seq_symm (x.go j), d_seq]
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow, one_pow, ← pow_mul]
  exact b
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric

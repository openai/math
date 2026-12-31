module

public import OAI.NumberTheory.Langlands.Score.NormalizedLaw
public import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.Concavity

/-!
# Bounds in normalized distance
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Score

open MeasureTheory

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {F G H : Score L} {a b : ℝ}

theorem InRange.nd2_zero_le (hf : F.InRange (-a) a) (ha : 0 ≤ a) :
    F.nd2 0 ≤ a := by
  apply le_of_sq_le_sq _ ha
  rw [nd2_zero_sq, npair_self_eq_integral, integral_nlaw]
  refine div_le_of_le_mul₀ (rk_nonneg _) (sq_nonneg _) ?_
  rw [mul_comm, ← law_real_univ F, ← smul_eq_mul, ← integral_const _]
  exact integral_mono_ae hf.l2 (integrable_const _) ((F.ae_mem_iff.mpr hf).mono
    fun x hx => sq_le_sq' hx.1 hx.2)

theorem n_l2_zero : (0 : Score L).L2 := by
  have h : (0 : Score L).InRange 0 0 := ⟨le_rfl, le_rfl⟩
  exact h.l2

theorem InRange.nd2_le (hf : F.InRange (-a) a) (hg : G.InRange (-b) b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : F.nd2 G ≤ a + b :=
  (nd2_triangle hf.l2 n_l2_zero hg.l2).trans (add_le_add (hf.nd2_zero_le ha)
    ((nd2_comm _ _).le.trans (hg.nd2_zero_le hb)))

theorem nd2_sq_combo_le (hf : F.L2) (hg : G.L2) (hh : H.L2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (F.scale a + G.scale b).nd2 H ^ 2 ≤
      a * F.nd2 H ^ 2 + b * G.nd2 H ^ 2 - a * b * F.nd2 G ^ 2 := by
  rw [nd2_sq_eq, nd2_sq_eq, nd2_sq_eq, nd2_sq_eq, ← mul_div_assoc, ← mul_div_assoc,
    ← mul_div_assoc, ← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (d2_sq_combo_le hf hg hh ha hb hab) (rk_nonneg _)

end OAI.NumberTheory.Langlands.Score

module

public import OAI.NumberTheory.RankCircuits.Sharp.LP.Iterate
public import OAI.NumberTheory.RankCircuits.Sharp.LP.Coarse

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.LP

open Real Filter

theorem solution : Solution where
  coarse := Coarse.main
  sharp C ci := by
    obtain ⟨A,hA⟩ := eventually_atTop.mp (large_eventually ci)
    have ten := (hA A le_rfl).ten
    let D := 16 + 20*C*A
    have hd : 16 ≤ D := le_add_of_nonneg_right (by positivity)
    refine ⟨D, by linarith, ?_⟩
    intro M p hm hp hp' R X K hx hk seed hard soft g _
    have hl : 1 ≤ 2*log (3/p) := by
      have ge : 3 ≤ 3/p := (le_div_iff₀ hp).mpr (by linarith)
      linarith [log_le_log (by norm_num) ge,
        one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 3)]
    let G := A * (2*log (3/p))
    have hG : A ≤ G := le_mul_of_one_le_right (by positivity) hl
    have big : ∀ y ≥ G, Large C y := fun y hy => hA y (hG.trans hy)
    have fee : exp (-G) ≤ p := by
      rw [← le_log_iff_exp_le hp]
      have ge : 2*log (3/p) ≤ G :=
        le_mul_of_one_le_left (by linarith) (by linarith)
      have e := log_div (by norm_num : (3:ℝ) ≠ 0) hp.ne'
      linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 3)]
    have r := Iterate.up big hm hard (Iterate.clip big fee hx hk seed soft) g
    apply r.mono _ le_rfl
    rw [mul_add, ← add_assoc, div_eq_mul_inv _ M]
    apply add_le_add
    · unfold G at fee ⊢
      unfold D
      linear_combination 2*fee + 8*p*hl + 2*hp.le
    · rw [mul_assoc]
      gcongr

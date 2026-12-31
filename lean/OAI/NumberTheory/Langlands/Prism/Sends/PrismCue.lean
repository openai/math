module

public import OAI.NumberTheory.Langlands.PrismStrip
public import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.BTBasic
import OAI.Combinatorics.Langlands.GapSup

/-! Cue inequality by the strip sandwich. -/

public section
namespace OAI.NumberTheory.Langlands.Prism

open Combinatorics.Langlands

variable {L X : Type*} [CompleteLattice L] [Ranked L]
    [Lattice X] [Ranked X] [BT X] [RankCC X] {o : X}
    {R : Prism L o} {F G : Score L} {x y : X} {a b : ℝ}

theorem Sends.cue (hx : R.Sends F x) (hy : R.Sends G y) (h : a ≤ b) :
    gap (R.strip a b (F.ge b)) (R.strip a b (G.ge a)) ≤ gap x y := by
  refine (gap_mono_left (le_inf (hx.strip_le ..) (R.strip_le h _)) _).trans ?_
  refine (gap_anti_right ((hy.clip_le h).trans (R.strip_mono _ _ (G.gt_le_ge _))) _).trans ?_
  refine (gap_inf₂ ..).trans ?_
  rw [gap_self, add_zero]
  exact (gap_sup₂ ..).trans (by simp)

theorem Sends.cue_scale {r T : ℝ} (hx : R.Sends (F.scale T) x) (hy : R.Sends (G.scale T) y)
    (s : ℝ) (hr : 0 < r) (ht : 0 < T) (h : b-a=r*T) :
    gap (R.strip a b (F.ge (s+r))) (R.strip a b (G.ge s)) ≤ gap x y := by
  rw [← gap_shift_shift _ _ (s*T-a), shift_strip, shift_strip,
    show a + (s*T-a) = s*T by ring, show b + (s*T-a) = (s+r)*T by linarith]
  simpa only [Score.ge_scale _ ht, mul_div_cancel_right₀ _ ht.ne'] using
    hx.cue hy (show s*T ≤ (s+r)*T by nlinarith)

end OAI.NumberTheory.Langlands.Prism

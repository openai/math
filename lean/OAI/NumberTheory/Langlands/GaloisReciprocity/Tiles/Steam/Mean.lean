module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pressure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Centered inputs give centered board answers
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands
open Logic.Langlands.Pulse

variable [Scope] [Clock] {L : ∀ [Tick], Mill} {A : ∀ [Tick], Alphabet}
  {r : ∀ [Tick], Recipe L A} {z : ∀ [Tick], L.F.board.Flag A}

lemma Steam.centered (h : Steam r z) (w : Often L.Works)
    (k : Often (∀ i : r.cell, (r.x i).mean = 0)) : ink z.mean = 0 := by
  have test (c : ℝ) : 0 ≤ ink (c * z.mean) := by
    let y : ∀ [Tick], L.F.board.Flag A := Score2.constant c
    have t := h.test (.refl A) y
    have ty : Tame y := by
      have e : dot y y = uf.std (c*c) := by
        rw [← ink_std]
        apply ink_congr; pulse [w] with g
        rw [Score2.pairing_eq]; simp [y, Score.pair_constant, g.sound.board_rank]
      rw [tame_dot,e]; exact (limited_std _).moderate
    have fy : Free r.mass (L.F.cost r.side) y := by
      refine ⟨y,.refl _,?_,0,ink_zero,?_⟩
      · unfold Fits; have d : Huge (glim cap) := glim_cap.symm ▸ rich
        pulse [(limited_std |c|).lt d] with p
        have f : y.InRange c c := ⟨le_rfl,le_rfl⟩
        exact f.mono (abs_le.mp p.le).1 (abs_le.mp p.le).2
      · pulse [w] with g
        simp [y,Fee.toll,g.sound.cost_total]
    rw [← ink_zero]
    refine (ink_le ?_).trans ((t ty fy).trans (ink_le ?_))
    · pulse [k] with p
      simp [Recipe.board,y,Score2.pairing_eq,Score.pair_constant,p]
    · pulse
      simp [y,Score2.pairing_eq,Score.pair_constant,mul_comm]
  exact le_antisymm (by simpa [ink_neg] using test (-1)) (by simpa using test 1)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

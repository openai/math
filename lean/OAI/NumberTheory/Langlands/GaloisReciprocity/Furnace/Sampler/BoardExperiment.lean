module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Lottery
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Sampler.Draw
import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.BoardScope
import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Scope.Good.AllScope
import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Sampler.Resample
import OAI.NumberTheory.Langlands.GaloisReciprocity.ReduceOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.SplitOps

/-!
# The board experiment has perfect sample inequalities
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
open _root_.MeasureTheory Set

open Surface

variable {K : Sky} {S : Static} {F : Surface K S}
variable {A B : Alphabet} {P : F.Plan A} {δ : ℝ}

namespace Sampler
variable (σ : Sampler P δ) (h : F.Sound) (w : σ.Sample)

private theorem meter (f : Port A B) (Z : F.board.Flag B) :
    ((boardScope P).meter σ).sum w f Z =
      (Score2.ind ((F.slot (σ.source w)).push f (σ.x h w))).pair
        ((F.reduce (σ.source w)).flag Z) := by
  rw [Meter.sum, (σ.split h w).pair_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Beam.flag_ind, Beam.cut_push, σ.proj, ← Beam.flag_comp,
    show (F.proj (σ.partition w) i).comp _ = _ from
      h.toSlotLaw.res_reduce ((σ.partition w).mask i)]
  exact Board.tick σ f Z i _

private def board_exp : Experiment σ.p δ ((boardScope P).meter σ) (σ.y h)
    (F.cost P.side) P.c where
  m := fraction P
  lot := σ.lot
  low _ := 0
  high _ := 0
  rank := h.board_rank
  pos := σ.valid.mass_pos
  total := by rw [h.cost_total]; exact mul_nonneg (by positivity) σ.valid.mass_pos.le
  low_exp := by rw [σ.p.expect_const]; positivity
  high_exp := by rw [σ.p.expect_const]; positivity
  range := σ.range h
  lip i a u w n :=
    (Board.good σ h.toSlotLaw).lip σ _ _ i a fun _ =>
      ((h.toSlotLaw.reduction (P.cell i a.1)).d1_le _ _).trans (σ.resample h u i w n)
  test w _ f Z hz := by
    have t := h.support (σ.active h w) ((F.slot _).push f (σ.x h w)) Z ⟨_,_,hz⟩
    rw [h.resp_push (σ.active h w), σ.mass, add_comm] at t
    rw [meter σ h, sub_zero, EReal.coe_sub, EReal.sub_le_iff_le_add (by simp) (by simp)]
    exact t
  self w := by
    have t := h.support_eq (σ.active h w) (σ.x h w)
    rw [σ.mass, add_comm] at t
    rw [meter σ h, Rack.push_refl, add_zero, EReal.coe_sub,
      EReal.le_sub_iff_add_le (by simp) (by simp)]
    exact t.ge

theorem board : Likely σ.p δ (fun w => Supported (σ.draw h w) δ) := by
  have g := (Board.good σ h.toSlotLaw).likely σ (board_exp σ h)
    (fun w => (σ.mean h w).trans (σ.rank h w))
  have eq (C) : (boardScope P).obj (B := C) = P.boardPair := by funext f Z; exact Board.obj f Z
  simp_rw [eq] at g
  exact g

end Sampler
end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

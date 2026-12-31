module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Site
import OAI.NumberTheory.Langlands.RankHomLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.WindowEvalSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowMixSpec

/-! Window compatibility discharge. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticIntersections
open Arith

theorem windowUp : WindowUp where
  hom v a b A D := ⟨v.lftHom a b A D, fun _ => rfl, rfl⟩
  up P p _ a b A D X := by rw [up_apply]; exact (P.spec p).sp_lft ..

namespace Pose.Stage

open scoped RankMetric

theorem weave : Weave where
  backAt s A B := ⟨s.place.rgtHom 0 s.r A B, fun _ => rfl, rfl⟩
  sp_back s _ _ _ := by rw [back_apply]; exact s.spec.sp_rgt ..
  len_left _ _ _ e _ := e.len_lft ..
  len_right _ _ _ e _ := e.len_rgt ..

  rk_rect_left s A B X y := by
    rw [inf_comm]
    refine A.dense.induction ?_ ?_ X
    · exact (fun X hx => s.spec.rk_rgt_inf_sp _ _ _ _ hx _)
    refine isClosed_eq ?_ (continuous_rk.mul continuous_const)
    exact continuous_rk.comp (continuous_const.inf
      ((s.place.lftHom ..).continuous.comp (s.spec.continuous_sp ..)))
  rk_rect_right s A B x Y := by
    rw [mul_comm]
    refine B.dense.induction ?_ ?_ Y
    · exact (fun Y hy => s.spec.rk_lft_inf_sp _ _ _ _ hy _)
    refine isClosed_eq ?_ (continuous_rk.mul continuous_const)
    exact continuous_rk.comp (continuous_const.inf
      ((s.place.rgtHom ..).continuous.comp (s.spec.continuous_sp ..)))

end Pose.Stage
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

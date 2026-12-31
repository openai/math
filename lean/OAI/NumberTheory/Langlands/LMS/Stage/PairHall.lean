module

import OAI.NumberTheory.Langlands.LMS.Basic

public import OAI.NumberTheory.Langlands.LMS.Stage.ColumnPack
public import OAI.NumberTheory.Langlands.Rack.LeftEmb.ArkDim

/-!
# Room embeddings into passive column
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage

open Rack Arrows Rows

variable {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {n : I → ℝ}
    [AtlasTheorem] [AtlasTheory] (U : Stage C n)
    {g h : Grade C} {X : block g} {P : block h} {A B : Row C} {i}
    (j : Frame X A) (k : Frame P B)
    (Q : U.hall i X) (S : U.hall i (blockTensor g h X P))

lemma see_zero : U.see j Q 0 = 0 :=
  (U.link g).asRoom_zero _ _

lemma see_shift (x t) : U.see j Q (shift x t) = shift (U.see j Q x) t :=
  (U.link g).asRoom_shift _ _ _ _

lemma rk_see (hA : A.dim = 1) (x) : rk (U.see j Q x) = rk x :=
  ((U.link g).rk_asRoom j Q x).trans (by rw [hA, one_mul])

lemma gap_see (hA : A.dim = 1) (x y) : gap (U.see j Q x) (U.see j Q y) = gap x y := by
  rw [gap, ← OrderIso.map_inf, U.rk_see j Q hA, U.rk_see j Q hA, gap]

def steer (u : Q) : S :=
  U.see (j.tensor k) S ((U.L i).mul ((U.see j Q).symm u) 0)

def viewRight (y : U.L i B) : S :=
  U.see (j.tensor k) S ((U.L i).mul 0 y)

lemma steer_see (x) :
    U.steer j k Q S (U.see j Q x) =
      U.see (j.tensor k) S ((U.L i).mul x 0) := by rw [steer, OrderIso.symm_apply_apply]

lemma steer_zero : U.steer j k Q S 0 = 0 := by
  rw [← U.see_zero j Q, steer_see, LMS.mul_zero_zero, see_zero]

lemma viewRight_zero : U.viewRight j k S 0 = 0 := by
  rw [viewRight, LMS.mul_zero_zero, see_zero]

variable (hA : A.dim = 1) (hAB : (A * B).dim = 1)


include hA hAB in
lemma steer_emb : LeftEmb (U.steer j k Q S) where
  gaps x y := by
    obtain ⟨x,rfl⟩ := (U.see j Q).surjective x
    obtain ⟨y,rfl⟩ := (U.see j Q).surjective y
    rw [steer_see, steer_see, U.gap_see _ S hAB, U.gap_see _ Q hA, LMS.gap_mul_left]
  shifts x t := by
    obtain ⟨x,rfl⟩ := (U.see j Q).surjective x
    rw [← see_shift, steer_see, steer_see, LMS.shift_mul, see_shift]

include hAB in
lemma viewRight_emb : LeftEmb (U.viewRight j k S) where
  gaps x y := by rw [viewRight, viewRight, U.gap_see _ S hAB, LMS.gap_mul_right]
  shifts x t := by rw [viewRight, viewRight, LMS.mul_shift, see_shift]

end OAI.NumberTheory.Langlands.LMS.Stage

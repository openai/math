module

public import OAI.NumberTheory.Langlands.LMS.RevalueAPI
public import OAI.NumberTheory.Langlands.LMS.CompletionAPI
import OAI.ArithmeticGeometry.Langlands.PreCompletion
import OAI.NumberTheory.Langlands.LMS.ShearLe
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# The revaluation theorem

The meet in the shear-gap axiom has a purely structural expression: calculate in
the original LMS. Thus the shear-gap axiom holds for the new rank as well.
-/

namespace OAI.NumberTheory.Langlands.LMS

open ArithmeticGeometry.Langlands

universe u

private theorem inf_shear {C : Ac} [Tensor C] [Rows C] {t : Bool} (S : LMS C t)
    {A : Row C} (x y : S A) :
    S.act (.shear (.refl A) (aid _)) (S.sum .rfl x y) ⊓ S.sum .rfl x y =
      S.sum .rfl (x ⊓ y) y := by
  have h := S.sum_mono (.refl A) (inf_le_left (a := x) (b := y)) (le_refl y)
  have u := S.act_mono (.shear (.refl A) (aid _)) h
  rw [(S.shear_sum_eq_iff ..).mpr inf_le_right] at u
  refine (eq_of_le_of_rk_ge (le_inf u h) ?_).symm
  have r (a : S A) : 2 * rk (S.sum .rfl a y) = rk a + rk y := by
    apply mul_left_cancel₀ A.dim_ne_zero
    rw [← mul_assoc, mul_two, mul_add, ← S.rk_sum .rfl, Row.dim_sum]
  have k := S.gap_shear x y
  rw [gap, S.rk_act, mul_sub, r, gap] at k
  linarith [r (x ⊓ y)]

public instance [CompletionTheory.{u}] : RevalueAPI.{u} where
  exists_hom {C} _ _ {_} S v mono modular zero sh act sum mul int := by
    let P : PreLMS C := {
      S with
      val A := {
        rk := .ofFn v (fun _ _ => mono) modular
        sh := shift
        sh_zero := shift_zero
        sh_sh := shift_shift
        sh_mono := shift_mono
        rk_sh := sh
        integrable_gap := int
      }
      rk_zero := zero
      act_mulComm x y := congrArg _ (S.act_mulComm x y)
      rk_act := act
      rk_sum := sum
      rk_mul := mul
      mul_mono := S.mul_mono
      mul_sup_right := S.mul_sup_right
      inf_shear := inf_shear S
    }
    obtain ⟨K⟩ := P.exists_completion
    exact ⟨K.space, {
      toFun := K.send
      map_zero := K.send_zero
      map_shift := K.send_sh
      map_act := K.send_act
      map_sum := K.send_sum
      map_mul := K.send_mul
      map_sup := K.send_sup
      map_inf := K.send_inf
    }, K.rk_send, K.dense⟩

end OAI.NumberTheory.Langlands.LMS

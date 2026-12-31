module

public import OAI.NumberTheory.Langlands.LMS.CenterGeo
public import OAI.NumberTheory.Langlands.EN.Solar.SolarDefs

/-!
# Solar map of entropy geometries on centered points
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Solar

open EN Lab

variable {C : Ac.{0}} [Tensor C] [Rows C] {K : LabelKit} [CenterAPI.{0}]
  {S T : LMS C} (R : S.Solar T) (F : SGFun K.groupoid (Row.core C))

def centerSolar : EN.Solar (S.centerGeo F) (T.centerGeo F) where
  app x := T.asCenter F (R (S.unCenter F x)) (by
    rw [Centered, ← R.map_mul, R.dist_zero, R.dist_zero]
    exact S.centered_unCenter F x)
  norm x := R.dist_zero (S.unCenter F x)
  dist_le x y := R.dist_le (S.unCenter F x) (S.unCenter F y)
  map_push e x := T.unCenter_injective F (R.map_act (F.iso e) (S.unCenter F x))
  map_tens x y := T.unCenter_injective F <| by
    let a := S.unCenter F x
    let b := S.unCenter F y
    change R (S.regMul F a b) = T.regMul F (R a) (R b)
    rw [regMul, R.map_act, R.map_mul, regMul]
  map_warm _ _ := rfl

@[simp] theorem unCenter_centerSolar {A : Lab K} (x : State (S.centerGeo F) A) :
    T.unCenter F (R.centerSolar F x) = R (S.unCenter F x) := rfl

end OAI.NumberTheory.Langlands.LMS.Solar

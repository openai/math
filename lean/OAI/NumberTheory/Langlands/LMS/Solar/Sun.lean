module

public import OAI.NumberTheory.Langlands.LMS.SolarDefs
public import OAI.NumberTheory.Langlands.EN.SunMap.SunDefs

/-!
# From solar maps of local metric systems to sun maps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Solar

variable {t t' : Bool}

section

variable {C : Ac} [Tensor C] [Rows C]

def refl (S : LMS C t) : Solar S S where
  toFun x := x
  dist_le _ _ := le_rfl
  dist_zero _ := rfl
  map_shift _ _ := rfl
  map_act _ _ := rfl
  map_sum _ _ _ := rfl
  map_mul _ _ := rfl

@[simp] theorem refl_apply {S : LMS C t} {A} (x : S A) : refl S x = x := rfl

end

variable {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C t} {T : LMS C t'}

def sunMap (R : S.Solar T) (A : Row C) : EN.SunMap (S A) (T A) where
  toFun x := R x
  norm := R.dist_zero
  dist_le := R.dist_le

@[simp] theorem sunMap_apply (R : S.Solar T) {A} (x : S A) :
    R.sunMap A x = R x := rfl

end OAI.NumberTheory.Langlands.LMS.Solar

module

public import Mathlib.LinearAlgebra.Matrix.RowCol

/-!
# One excursion's shear coefficient

Wire convention (*Arithmetic estimates* §H). The external input (or test covector)
indexes a **column**; this is true even for a hot-side move.
Thus:

* Cold shear: M sends external to main and positive wire shear
  actually uses M.
* Hot shear: M sends external dual to main dual, and positive wire
  shear actually uses Mᵀ, from main to external.
* Labels use the opposite matrix (`barb`), and **subtraction**.

`pluck rev j v` gives the j-th column ±v.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Matrix

variable {R S I : Type*} [DecidableEq I]

def pluck [Neg R] [Zero R] (rev : Bool) (j : I) (v : I → R) : Matrix I I R :=
  updateCol 0 j (if rev then -v else v)

@[simp] theorem pluck_apply [Neg R] [Zero R] (rev : Bool) (j : I) (v : I → R) (a b : I) :
    pluck rev j v a b = if b = j then (if rev then -v a else v a) else 0 := by
  cases rev <;> simp [pluck, updateCol_apply]

theorem map_pluck [AddGroup R] [AddGroup S]
    {F : Type*} [FunLike F R S] [AddMonoidHomClass F R S]
    (f : F) (rev : Bool) (j : I) (v : I → R) :
    (pluck rev j v).map f = pluck rev j (f ∘ v) := by
  ext; simp [apply_ite f]

theorem sum_pluck [AddCommGroup R] [Fintype I] (rev : Bool) (M : Matrix I I R) :
    ∑ j, pluck rev j (M.col j) = if rev then -M else M := by
  ext
  cases rev <;> simp [Matrix.sum_apply]

theorem mul_pluck [NonUnitalNonAssocRing R] [Fintype I] (M : Matrix I I R)
    (rev : Bool) (j : I) (v : I → R) :
    M * pluck rev j v = pluck rev j (M *ᵥ v) := by
  cases rev <;> simp [pluck, mul_updateCol, mulVec_neg]

theorem pluck_true [AddGroup R] (j : I) (v : I → R) :
    pluck true j v = -pluck false j v := by
  ext a b; by_cases hb : b = j <;> simp [hb]

def barb (hot : Bool) (M : Matrix I I R) : Matrix I I R :=
  if hot then M else Mᵀ

omit [DecidableEq I] in section
@[simp] theorem barb_true (M : Matrix I I R) : barb true M = M := rfl
@[simp] theorem barb_false (M : Matrix I I R) : barb false M = Mᵀ := rfl

theorem barb_add [Add R] (hot : Bool) (M N : Matrix I I R) :
    barb hot (M + N) = barb hot M + barb hot N := by
  cases hot <;> rfl

theorem barb_map (hot : Bool) (M : Matrix I I R) (f : R → S) :
    (barb hot M).map f = barb hot (M.map f) := by
  cases hot <;> rfl

end

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

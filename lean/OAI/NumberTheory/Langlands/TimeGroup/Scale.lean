module

public import OAI.NumberTheory.Langlands.TimeGroup
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # The exponential of the time projection -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.TimeGroup

open Langlands

variable {G : Type*}

/-- Scale factor, denoted `R(z)` in Paper 2. -/
def scale (z : TimeGroup G) : ℝ := Real.exp z.1.toAdd

theorem scale_pos (z : TimeGroup G) : 0 < scale z := Real.exp_pos _

theorem scale_ne_zero (z : TimeGroup G) : scale z ≠ 0 := (scale_pos z).ne'

@[fun_prop] theorem continuous_scale [TopologicalSpace G] :
    Continuous (scale : TimeGroup G → ℝ) :=
  continuous_fst.toAdd.rexp

@[simp] theorem scale_one [One G] : scale (1 : TimeGroup G) = 1 :=
  Real.exp_zero

theorem scale_mul [Mul G] (x y : TimeGroup G) :
    scale (x * y) = scale x * scale y :=
  Real.exp_add ..

@[simp] theorem scale_inv [Inv G] (z : TimeGroup G) : scale (z⁻¹) = (scale z)⁻¹ :=
  Real.exp_neg ..

theorem scale_div [Div G] (x y : TimeGroup G) :
    scale (x / y) = scale x / scale y :=
  Real.exp_sub ..

@[simp] theorem scale_map {H : Type*} [Monoid G] [Monoid H]
    [TopologicalSpace G] [TopologicalSpace H] (f : G →ₜ* H) (x : TimeGroup G) :
    scale (map f x) = scale x := rfl

end OAI.NumberTheory.Langlands.TimeGroup

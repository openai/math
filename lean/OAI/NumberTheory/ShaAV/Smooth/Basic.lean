module

public import OAI.NumberTheory.ShaAV.AV.Basic
public import OAI.NumberTheory.ShaAV.Smooth.Tangent
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Linear parameters at the identity of an abelian variety

We measure dimension directly by the identity tangent space.
`Params` bundles a linear projection in the canonical affine chart at the identity,
whose differential gives coordinates on the tangent space.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV.AV

variable (X : AV)

/-- Denominator coordinate for the identity chart. -/
def den : X.ι := X.lead 0

/-- Dimension: dimension of the identity tangent space. -/
def g : ℕ := Module.finrank ℂ (X.tangent 0 X.den)

@[simp] theorem coord_zero_den : X.coord 0 X.den = 1 :=
  (X.normalized 0).choose_spec.1

/-- Linear parameters at the identity. -/
structure Params where
  mat : Fin X.g → X.ι → ℂ
  center : ∀ a, ∑ j, mat a j * X.coord 0 j = 0
  sep : ∀ v ∈ X.tangent 0 X.den, (∀ a, ∑ j, mat a j * v j = 0) → v = 0

namespace Params

variable {X} (p : X.Params)

/-- Parameter values. Used where denominator coordinate is nonzero. -/
def eval (x : X) (a : Fin X.g) : ℂ :=
  ∑ j, p.mat a j * (X.coord x j / X.coord x X.den)

@[simp] theorem eval_zero : p.eval 0 = 0 := by
  funext a
  simp [eval, p.center]

/-- Parameters regular at a center: denominator nonzero and parameters
separate tangent vectors. -/
def Reg (x : X) : Prop :=
  X.coord x X.den ≠ 0 ∧
    ∀ v ∈ X.tangent x X.den, (∀ a, ∑ j, p.mat a j * v j = 0) → v = 0

theorem reg_zero : p.Reg 0 :=
  ⟨by simp, p.sep⟩

/-- Coefficients defined over a subfield. -/
def Defined (F : IntermediateField ℚ ℂ) : Prop :=
  ∀ a j, p.mat a j ∈ F

theorem Defined.mono {p : X.Params} {F K : IntermediateField ℚ ℂ} (h : p.Defined F)
    (hle : F ≤ K) : p.Defined K :=
  fun a j => hle (h a j)

end Params
end SAV.AV

module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Tactic.Linarith

/-!
# Hilbert completion of a PSD form over ℚ

Given an ℝ-valued symmetric bilinear form on a rational vector space with
nonnegative diagonal, we have the natural real Hilbert space taking the
completion. The original vector space maps into this completion preserving
the form, with dense range.

We prove existence by extending scalars to ℝ (with positivity by density of
ℚ) and then uniformly completing the resulting pre-Hilbert space.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

universe u

variable {E : Type u} [AddCommGroup E] [Module ℚ E]

variable (E) in
/-- A PSD form on a rational vector space. -/
structure RatPSD where
  /-- The underlying bilinear form -/
  bil : E →ₗ[ℚ] E →ₗ[ℚ] ℝ
  comm (x y : E) : bil x y = bil y x
  nonneg_diag (x : E) : 0 ≤ bil x x

namespace RatPSD

variable (q : RatPSD E)

/-- The associated quadratic form; also available by coercion. -/
def square (x : E) : ℝ := q.bil x x

instance : CoeFun (RatPSD E) (fun _ => E → ℝ) := ⟨square⟩

@[simp] lemma bil_diag (x : E) : q.bil x x = q x := rfl

lemma nonneg (x : E) : 0 ≤ q x := q.nonneg_diag x

@[simp] lemma at_zero : q 0 = 0 := by rw [← q.bil_diag, map_zero]

lemma add (x y : E) : q (x + y) = q x + q y + 2 * q.bil x y := by
  rw [← bil_diag q (_+_), map_add q.bil, LinearMap.add_apply, map_add, map_add,
    bil_diag, bil_diag, q.comm y x]
  ring

lemma smul (r : ℚ) (x : E) : q (r • x) = (r:ℝ)^2 * q x := by
  rw [← bil_diag q (_ • _), map_smul q.bil, LinearMap.smul_apply, map_smul,
    bil_diag, Rat.smul_def, Rat.smul_def, pow_two, mul_assoc]

@[ext] lemma ext {q q' : RatPSD E} (h : ∀ x, q x = q' x) : q = q' := by
  have : q.bil = q'.bil := by
    ext x y
    have e := h (x+y)
    rw [q.add, q'.add, h x, h y] at e
    linarith
  cases q; cases q'
  congr

/-- Seminorm coming from the PSD form. -/
def norm (x : E) : ℝ := √(q x)

lemma norm_nonneg (x : E) : 0 ≤ q.norm x := Real.sqrt_nonneg _

@[simp] lemma norm_sq (x : E) : q.norm x ^ 2 = q x := Real.sq_sqrt (q.nonneg x)

instance : Zero (RatPSD E) :=
  ⟨⟨0, fun _ _ => rfl, fun _ => le_refl (0:ℝ)⟩⟩

@[simp] lemma zero_apply (x : E) : (0 : RatPSD E) x = 0 := rfl

variable {F : Type*} [AddCommGroup F] [Module ℚ F]

/-- Pullback along a linear map. -/
def comp (f : F →ₗ[ℚ] E) : RatPSD F where
  bil := q.bil.compl₁₂ f f
  comm _ _ := q.comm _ _
  nonneg_diag _ := q.nonneg _

@[simp] lemma comp_apply (f : F →ₗ[ℚ] E) (x : F) : q.comp f x = q (f x) := rfl

open scoped RealInnerProductSpace

/-- Witness that the associated Hilbert completion exists. -/
structure Model where
  space : Type u
  [instNorm : NormedAddCommGroup space]
  [instInner : InnerProductSpace ℝ space]
  [instComplete : CompleteSpace space]
  j : E →+ space
  dense : DenseRange j
  inner_eq (x y : E) : ⟪j x, j y⟫ = q.bil x y

attribute [instance] Model.instNorm Model.instInner Model.instComplete

section

open scoped TensorProduct
open TensorProduct
local notation "T" => ℝ ⊗[ℚ] E

variable [Module ℝ F]

private def extLinAux (f : E →ₗ[ℚ] F) : T →ₗ[ℝ] F :=
  AlgebraTensorModule.lift (LinearMap.toSpanSingleton ℝ _ f)

private lemma extLinAux_tmul (f : E →ₗ[ℚ] F) (r : ℝ) (x : E) :
    extLinAux f (r ⊗ₜ x) = r • f x := by
  rw [extLinAux, AlgebraTensorModule.lift_tmul]
  rfl

private def extLin : (E →ₗ[ℚ] F) →ₗ[ℚ] (T →ₗ[ℝ] F) where
  toFun := extLinAux
  map_add' f g := by ext; simp [extLinAux_tmul, smul_add]
  map_smul' r f := by ext; simp [extLinAux_tmul]

private lemma extLin_tmul (f : E →ₗ[ℚ] F) (r : ℝ) (x : E) :
    extLin f (r ⊗ₜ x) = r • f x := extLinAux_tmul ..

private def extBil : T →ₗ[ℝ] T →ₗ[ℝ] ℝ := extLin (extLin.comp q.bil)

private def inc : E →ₗ[ℚ] T := TensorProduct.mk ℚ ℝ E 1

private lemma extBil_inc (x y : E) : q.extBil (inc x) (inc y) = q.bil x y := by
  simp [extBil, inc, extLin_tmul]

private lemma extBil_comm (x y : T) : q.extBil x y = q.extBil y x := by
  have : q.extBil = q.extBil.flip := by
    ext
    simp [extBil, extLin_tmul, q.comm]
  exact congrArg (· x y) this

/-- Line-by-line density of the rational points. -/
private lemma fromInc (p : T → Prop)
    (h : ∀ x, p (inc x)) (hc : ∀ z w, IsClosed {r : ℝ | p (z + r • w)}) (x : T) :
    p x := by
  let P (z : T) := ∀ y, p (z + inc y)
  have step : ∀ z, P z → P (z + x) := by
    induction x with
    | add x y hx hy =>
      intro z hz
      rw [← add_assoc]
      exact hy _ (hx _ hz)
    | tmul r a =>
      intro z hz y
      have tm : r ⊗ₜ[ℚ] a = r • inc a := by simp [inc, smul_tmul']
      rw [tm, add_right_comm]
      refine Rat.denseRange_cast.induction_on r (hc _ _) (fun u => ?_)
      rw [Rat.cast_smul_eq_qsmul, ← map_smul, add_assoc, ← map_add]
      exact hz _
  simpa using step 0 (fun y => by simpa using h y) 0

private lemma extBil_nonneg : ∀ (x : T), 0 ≤ q.extBil x x := by
  refine fromInc _ (by intro x; rw [extBil_inc]; exact q.nonneg _) (fun z w => ?_)
  apply isClosed_le continuous_const
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  fun_prop

open UniformSpace UniformSpace.Completion

lemma exists_model : Nonempty q.Model := by
  let c : PreInnerProductSpace.Core ℝ T :=
    { inner := fun x y => q.extBil x y
      conj_inner_symm := fun x y => q.extBil_comm y x
      re_inner_nonneg := q.extBil_nonneg
      add_left := by intro x y z; rw [map_add q.extBil]; rfl
      smul_left := by intro x y z; rw [map_smul q.extBil]; rfl }
  let : SeminormedAddCommGroup T :=
    @InnerProductSpace.Core.toSeminormedAddCommGroup _ _ _ _ _ c
  let : InnerProductSpace ℝ T := .ofCore c
  have dense : DenseRange (inc (E := E)) :=
    fromInc _ (fun x => subset_closure ⟨_, rfl⟩)
      (fun _ _ => isClosed_closure.preimage (by fun_prop))
  exact ⟨{
    space := Completion T
    j := ({ toFun := fun x => (inc x : T),
            map_zero' := by rw [map_zero]; exact coe_zero
            map_add' := by intro x y; rw [map_add]; exact coe_add _ _ } : E →+ Completion T)
    dense := denseRange_coe.comp dense (continuous_coe _)
    inner_eq := fun x y => (inner_coe _ _).trans (q.extBil_inc _ _)
  }⟩

end

/-- Chosen model of the Hilbert completion. -/
def model : q.Model := Classical.choice q.exists_model


end RatPSD

end OAI.NumberTheory.Langlands

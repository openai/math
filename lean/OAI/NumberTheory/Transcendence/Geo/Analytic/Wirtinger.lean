module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! # Wirtinger operators

Complex-linear and antilinear projections on real linear maps.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

/- Opt-in instances to speed up some scalar tower searches. -/
namespace QuickTower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]

scoped instance (priority := high) tower : IsScalarTower ℝ ℂ E := by infer_instance
scoped instance (priority := high) comm : SMulCommClass ℝ ℂ E := by infer_instance
scoped instance (priority := high) comm' : SMulCommClass ℂ ℝ E := by infer_instance

end QuickTower

open scoped QuickTower

namespace Wirtinger

open Complex (I)
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]

@[expose] def IsPlus (T : E →L[ℝ] F) : Prop := ∀ x, T (I • x) = I • T x
@[expose] def IsMinus (T : E →L[ℝ] F) : Prop := ∀ x, T (I • x) = -(I • T x)

variable {T : E →L[ℝ] F} {S : F →L[ℝ] G}

private theorem cast_smul (r : ℝ) (x : E) : (r : ℂ) • x = r • x :=
  IsScalarTower.algebraMap_smul ℂ r x

theorem IsPlus.map_smul (h : IsPlus T) (z : ℂ) (x : E) : T (z • x) = z • T x := by
  rw [← Complex.re_add_im z]
  simp only [add_smul, mul_smul, cast_smul, map_add, _root_.map_smul, h _]

theorem IsMinus.map_smul (h : IsMinus T) (z : ℂ) (x : E) : T (z • x) = conj z • T x := by
  rw [← Complex.re_add_im z]
  simp only [add_smul, mul_smul, cast_smul, map_add, _root_.map_smul, h _, map_mul,
    Complex.conj_ofReal, Complex.conj_I, neg_smul]

@[expose] def IsPlus.linear (h : IsPlus T) : E →L[ℂ] F where
  __ := T
  map_smul' := h.map_smul

@[expose] def IsMinus.antilinear (h : IsMinus T) : E →L⋆[ℂ] F where
  __ := T
  map_smul' := h.map_smul

@[simp] theorem isPlus_restrictScalars (T : E →L[ℂ] F) : IsPlus (T.restrictScalars ℝ) :=
  fun _ => T.map_smul _ _

theorem IsPlus.comp (hS : IsPlus S) (hT : IsPlus T) : IsPlus (S.comp T) := by
  intro x; simp [hT x, hS _]

theorem IsMinus.comp (hS : IsMinus S) (hT : IsPlus T) : IsMinus (S.comp T) := by
  intro x; simp [hT x, hS _]

theorem IsPlus.comp_minus (hS : IsPlus S) (hT : IsMinus T) : IsMinus (S.comp T) := by
  intro x; simp [hT x, hS _]

theorem IsMinus.comp_minus (hS : IsMinus S) (hT : IsMinus T) : IsPlus (S.comp T) := by
  intro x; simp [hT x, hS _]

/-- Projection on the complex-linear part. -/
def plus : (E →L[ℝ] F) →ₗ[ℂ] (E →L[ℝ] F) where
  toFun T := (2:ℂ)⁻¹ • (T - I • T.comp (I • ContinuousLinearMap.id ℝ E))
  map_add' _ _ := by simp [smul_add, add_sub_add_comm]
  map_smul' c _ := by
    simp only [RingHom.id_apply, ContinuousLinearMap.smul_comp]
    rw [smul_comm I c, ← smul_sub, smul_comm]

/-- Projection on the antilinear part. -/
def minus : (E →L[ℝ] F) →ₗ[ℂ] (E →L[ℝ] F) := LinearMap.id - plus

variable (T)

@[simp] theorem plus_add_minus : plus T + minus T = T := by simp [minus]

theorem plus_add_minus_apply (x : E) : plus T x + minus T x = T x :=
  DFunLike.congr_fun (plus_add_minus T) x

theorem plus_apply (x : E) :
    plus T x = (2:ℂ)⁻¹ • (T x - I • T (I • x)) := by rfl

theorem minus_apply (x : E) :
    minus T x = (2:ℂ)⁻¹ • (T x + I • T (I • x)) := by
  change T x - plus T x = _
  rw [plus_apply]
  module

theorem isPlus_plus : IsPlus (plus T) := by
  intro x
  rw [plus_apply, plus_apply, smul_comm I (2:ℂ)⁻¹, smul_sub I]
  simp [smul_smul, add_comm]

theorem isMinus_minus : IsMinus (minus T) := by
  intro x
  rw [minus_apply, minus_apply, smul_comm I (2:ℂ)⁻¹, smul_add I, ← smul_neg]
  simp [smul_smul]

@[simp] theorem plus_smul (z : ℂ) (x : E) : plus T (z • x) = z • plus T x :=
  (isPlus_plus _).map_smul ..

@[simp] theorem minus_smul (z : ℂ) (x : E) : minus T (z • x) = conj z • minus T x :=
  (isMinus_minus _).map_smul ..

theorem apply_smul (z : ℂ) (x : E) :
    T (z • x) = z • plus T x + conj z • minus T x := by
  rw [← plus_smul, ← minus_smul, plus_add_minus_apply]

variable {T}

theorem IsPlus.minus_eq (h : IsPlus T) : minus T = 0 := by ext x; simp [minus_apply, h x, smul_smul]
theorem IsMinus.plus_eq (h : IsMinus T) : plus T = 0 := by ext x; simp [plus_apply, h x, smul_smul]
theorem IsPlus.plus_eq (h : IsPlus T) : plus T = T := by simpa [h.minus_eq] using plus_add_minus T
theorem IsMinus.minus_eq (h : IsMinus T) : minus T = T := by simpa [h.plus_eq] using plus_add_minus T

theorem plus_eq_self : plus T = T ↔ IsPlus T :=
  ⟨fun h => h ▸ isPlus_plus T, IsPlus.plus_eq⟩
theorem minus_eq_self : minus T = T ↔ IsMinus T :=
  ⟨fun h => h ▸ isMinus_minus T, IsMinus.minus_eq⟩

theorem minus_eq_zero : minus T = 0 ↔ IsPlus T :=
  ⟨fun h => plus_eq_self.mp (by simpa [h] using plus_add_minus T), IsPlus.minus_eq⟩
theorem plus_eq_zero : plus T = 0 ↔ IsMinus T :=
  ⟨fun h => minus_eq_self.mp (by simpa [h] using plus_add_minus T), IsMinus.plus_eq⟩

@[simp] theorem plus_plus (T : E →L[ℝ] F) : plus (plus T) = plus T :=
  (isPlus_plus _).plus_eq
@[simp] theorem plus_minus (T : E →L[ℝ] F) : plus (minus T) = 0 :=
  (isMinus_minus _).plus_eq
@[simp] theorem plus_restrictScalars (T : E →L[ℂ] F) :
    plus (T.restrictScalars ℝ) = T.restrictScalars ℝ := (isPlus_restrictScalars _).plus_eq

theorem IsPlus.plus_post (h : IsPlus S) (T : E →L[ℝ] F) :
    plus (S.comp T) = S.comp (plus T) := by
  ext
  simp [plus_apply, h.map_smul]

theorem IsPlus.plus_pre (h : IsPlus T) (S : F →L[ℝ] G) :
    plus (S.comp T) = (plus S).comp T := by
  ext x
  simp [plus_apply, h x]

theorem IsMinus.plus_post (h : IsMinus S) (T : E →L[ℝ] F) :
    plus (S.comp T) = S.comp (minus T) := by
  ext
  simp [plus_apply, minus_apply, h.map_smul, map_ofNat, sub_eq_add_neg]

theorem IsMinus.plus_pre (h : IsMinus T) (S : F →L[ℝ] G) :
    plus (S.comp T) = (minus S).comp T := by
  ext x
  simp [plus_apply, minus_apply, h x, sub_eq_add_neg]

@[simp] theorem minus_plus (T : E →L[ℝ] F) : minus (plus T) = 0 :=
  (isPlus_plus _).minus_eq
@[simp] theorem minus_minus (T : E →L[ℝ] F) : minus (minus T) = minus T :=
  (isMinus_minus _).minus_eq
@[simp] theorem minus_restrictScalars (T : E →L[ℂ] F) :
    minus (T.restrictScalars ℝ) = 0 := (isPlus_restrictScalars _).minus_eq

theorem IsPlus.minus_post (h : IsPlus S) (T : E →L[ℝ] F) :
    minus (S.comp T) = S.comp (minus T) := by
  ext
  simp [minus_apply, h.map_smul]

theorem IsPlus.minus_pre (h : IsPlus T) (S : F →L[ℝ] G) :
    minus (S.comp T) = (minus S).comp T := by
  ext x
  simp [minus_apply, h x]

theorem IsMinus.minus_post (h : IsMinus S) (T : E →L[ℝ] F) :
    minus (S.comp T) = S.comp (plus T) := by
  ext
  simp [minus_apply, plus_apply, h.map_smul, map_ofNat, sub_eq_add_neg]

theorem IsMinus.minus_pre (h : IsMinus T) (S : F →L[ℝ] G) :
    minus (S.comp T) = (plus S).comp T := by
  ext x
  simp [minus_apply, plus_apply, h x, sub_eq_add_neg]

variable {f : E → F} {x : E}

theorem isPlus_fderiv (h : DifferentiableAt ℂ f x) : IsPlus (fderiv ℝ f x) := by
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact isPlus_restrictScalars _

theorem differentiableAt_iff (h : DifferentiableAt ℝ f x) :
    DifferentiableAt ℂ f x ↔ minus (fderiv ℝ f x) = 0 := by
  rw [minus_eq_zero]
  refine ⟨isPlus_fderiv, fun hf => ?_⟩
  exact (differentiableAt_iff_restrictScalars ℝ h).mpr ⟨hf.linear,rfl⟩

end Wirtinger
end OAI.NumberTheory.Transcendence.Analytic

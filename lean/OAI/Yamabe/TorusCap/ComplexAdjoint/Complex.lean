module

public import OAI.Yamabe.Monopole.TorusLieCoord
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace OAI

/-!
# Complexified gauge algebra in root coordinates

Soft data transverse to the axis live in exactly this space: if the two
transverse connection components are `a1 a2 : GaugeAlgebra`, we combine them into
`ComplexAdjoint.mk a1 a2` (representing `a1 + i a2`). The root coordinates are the
complex-linear extensions of `GaugeAlgebra.root`. In particular, `re`, `im` are
with respect to the original real form, not root-coordinate-wise.
-/

public noncomputable section

namespace Yamabe.TorusCap
open Yamabe.Monopole
open scoped InnerProductSpace

/-- Complexification of `GaugeAlgebra`. Instance setup analogous to `Spinor`. -/
def ComplexAdjoint : Type := EuclideanSpace ℂ Axis

namespace ComplexAdjoint

@[no_expose] instance : NormedAddCommGroup ComplexAdjoint :=
  (inferInstance : NormedAddCommGroup (EuclideanSpace ℂ Axis))
@[no_expose] instance : InnerProductSpace ℂ ComplexAdjoint :=
  (inferInstance : InnerProductSpace ℂ (EuclideanSpace ℂ Axis))
instance : InnerProductSpace ℝ ComplexAdjoint := InnerProductSpace.complexToReal
instance : FiniteDimensional ℂ ComplexAdjoint :=
  (inferInstance : FiniteDimensional ℂ (EuclideanSpace ℂ Axis))
instance : FiniteDimensional ℝ ComplexAdjoint := Module.Finite.trans ℂ ComplexAdjoint
instance : CompleteSpace ComplexAdjoint := by infer_instance

/-- Isometric identification via root coordinates. -/
def ortho : ComplexAdjoint ≃ₗᵢ[ℂ] EuclideanSpace ℂ Axis :=
  LinearIsometryEquiv.refl _ _

/-- One root (or Cartan) coordinate. -/
def root (a : Axis) : ComplexAdjoint →L[ℂ] ℂ :=
  EuclideanSpace.proj a ∘L ortho.toLinearIsometry.toContinuousLinearMap

@[simp] theorem ortho_apply (z : ComplexAdjoint) (a : Axis) : ortho z a = root a z := by rfl

@[ext] theorem ext {z z' : ComplexAdjoint} (h : ∀ a, root a z = root a z') : z = z' :=
  ortho.injective (WithLp.ofLp_injective 2 (funext h))

/-- Assemble from root coordinates. -/
def ofFun (f : Axis → ℂ) : ComplexAdjoint := ortho.symm (WithLp.toLp 2 f)

@[simp] theorem root_ofFun (a : Axis) (f : Axis → ℂ) : root a (ofFun f) = f a := by rfl

theorem root_real_smul (a : Axis) (r : ℝ) (z : ComplexAdjoint) : root a (r • z) = r • root a z :=
  (root a).map_smul_of_tower r z

theorem inner_eq (z z' : ComplexAdjoint) :
    ⟪z, z'⟫_ℂ = ∑ a, ⟪root a z, root a z'⟫_ℂ := by
  simp only [← ortho.inner_map_map, PiLp.inner_apply, ortho_apply]

theorem real_inner_eq (z z' : ComplexAdjoint) : ⟪z, z'⟫_ℝ = (⟪z, z'⟫_ℂ).re := by rfl

theorem finrank : Module.finrank ℂ ComplexAdjoint = 10 := by
  rw [ortho.toLinearEquiv.finrank_eq, finrank_euclideanSpace]
  simp [Axis]

theorem finrank_real : Module.finrank ℝ ComplexAdjoint = 20 := by
  rw [← Module.finrank_mul_finrank ℝ ℂ, finrank, Complex.finrank_real_complex]

private def inc : GaugeAlgebra →ₗ[ℝ] ComplexAdjoint where
  toFun x := ofFun fun a => GaugeAlgebra.root a x
  map_add' x y := by
    apply ext; intro a
    rw [root_ofFun, map_add, map_add, root_ofFun, root_ofFun]
  map_smul' r x := by
    apply ext; intro a
    rw [root_ofFun, map_smul, RingHom.id_apply, root_real_smul, root_ofFun]

private theorem root_inc (a : Axis) (x : GaugeAlgebra) : root a
    (inc x) = GaugeAlgebra.root a x := root_ofFun _ _

private theorem inner_inc (x y : GaugeAlgebra) : ⟪inc x, inc y⟫_ℂ = ↑(⟪x, y⟫_ℝ) := by
  simp only [inner_eq, root_inc]
  exact GaugeAlgebra.inner_root x y

/-- Combine real and imaginary parts. -/
def mk (x y : GaugeAlgebra) : ComplexAdjoint := inc x + Complex.I • inc y

@[simp] theorem root_mk (a : Axis) (x y : GaugeAlgebra) :
    root a (mk x y) = GaugeAlgebra.root a x + Complex.I * GaugeAlgebra.root a y := by
  rw [mk, map_add, map_smul, smul_eq_mul, root_inc, root_inc]

theorem real_inner_mk (x y x' y' : GaugeAlgebra) :
    ⟪mk x y, mk x' y'⟫_ℝ = ⟪x, x'⟫_ℝ + ⟪y, y'⟫_ℝ := by
  rw [real_inner_eq]
  simp [mk, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_inc]

private def mkLin : (GaugeAlgebra × GaugeAlgebra) →ₗ[ℝ] ComplexAdjoint := inc.coprod (Complex.I • inc)

private theorem mkLin_bijective : Function.Bijective mkLin := by
  have hi : Function.Injective mkLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x,y⟩ h
    change mk x y = 0 at h
    have hx := real_inner_mk x y x 0
    have hy := real_inner_mk x y 0 y
    rw [h, inner_zero_left, inner_zero_right, add_zero] at hx
    rw [h, inner_zero_left, inner_zero_right, zero_add] at hy
    exact Prod.ext (inner_self_eq_zero.mp hx.symm) (inner_self_eq_zero.mp hy.symm)
  refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi⟩
  rw [Module.finrank_prod, GaugeAlgebra.finrank, finrank_real]

/-- `mk` as a continuous linear equivalence. -/
def mkL : (GaugeAlgebra × GaugeAlgebra) ≃L[ℝ] ComplexAdjoint :=
  (LinearEquiv.ofBijective mkLin mkLin_bijective).toContinuousLinearEquiv

def re : ComplexAdjoint →L[ℝ] GaugeAlgebra :=
    (ContinuousLinearMap.fst ℝ GaugeAlgebra GaugeAlgebra) ∘L mkL.symm

def im : ComplexAdjoint →L[ℝ] GaugeAlgebra :=
    (ContinuousLinearMap.snd ℝ GaugeAlgebra GaugeAlgebra) ∘L mkL.symm

theorem mkL_apply (p : GaugeAlgebra × GaugeAlgebra) : mkL p = mk p.1 p.2 := by rfl
theorem mkL_symm_apply (z : ComplexAdjoint) : mkL.symm z = (re z, im z) := by rfl

@[simp] theorem re_mk (x y : GaugeAlgebra) : re (mk x y) = x :=
  congrArg Prod.fst (mkL.symm_apply_apply (x,y))

@[simp] theorem im_mk (x y : GaugeAlgebra) : im (mk x y) = y :=
  congrArg Prod.snd (mkL.symm_apply_apply (x,y))

@[simp] theorem mk_eta (z : ComplexAdjoint) : mk (re z) (im z) = z := mkL.apply_symm_apply z

theorem ext_re_im {z z' : ComplexAdjoint} (hr : re z = re z') (hi : im z = im z') : z = z' := by
  rw [← mk_eta z, hr, hi, mk_eta]

@[simp] theorem mk_zero : mk 0 0 = 0 := mkL.map_zero

theorem mk_add (x y x' y' : GaugeAlgebra) : mk (x+x') (y+y') = mk x y + mk x' y' :=
  mkL.map_add (x,y) (x',y')

theorem mk_smul (r : ℝ) (x y : GaugeAlgebra) : mk (r • x) (r • y) = r • mk x y :=
  mkL.map_smul r (x,y)

theorem mk_rot (x y : GaugeAlgebra) : mk (-y) x = Complex.I • mk x y := by
  unfold mk
  rw [map_neg, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, add_comm]

theorem re_rot (z : ComplexAdjoint) : re (Complex.I • z) = -im z := by
  rw [← mk_eta z, ← mk_rot, re_mk, im_mk]

theorem im_rot (z : ComplexAdjoint) : im (Complex.I • z) = re z := by
  rw [← mk_eta z, ← mk_rot, im_mk, re_mk]

end ComplexAdjoint
end Yamabe.TorusCap

end

end OAI

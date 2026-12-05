module

public import OAI.Yamabe.E4.Quaternion
public import OAI.Yamabe.Monopole.SpinSD

/-! The quaternionic frame identifies the symbol of the anti-self-dual Dirac block. -/

namespace OAI

/-!
# Principal symbol: self-dual differential and divergence

The symbol acts from `Source W` (one-forms) to `Target W` (self-dual + scalar),
twisted by a value space `W`.
-/

set_option autoImplicit false
public noncomputable section
open scoped RealInnerProductSpace

namespace Yamabe.AntiSelfDual
open Monopole

/-- One-forms with values in W, in an orthonormal frame. -/
abbrev Source (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] := E4 →L[ℝ] W

/-- Self-dual and scalar. -/
abbrev Target (W : Type) := DualityComponents W × W

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Tensoring with the metric dual of the input vector. -/
def flat : E4 →L[ℝ] W →L[ℝ] Source W :=
  (ContinuousLinearMap.smulRightL ℝ E4 W).comp (innerSL ℝ)

@[simp] theorem flat_apply (ξ : E4) (w : W) (v : E4) : flat ξ w v = ⟪ξ, v⟫ • w := by rfl

theorem sum_flat (a : Source W) :
    ∑ i, flat (E4.basis i) (a (E4.basis i)) = a := by
  ext v
  simp only [sum_apply, flat_apply, E4.basis, Rn.basis_inner, ← a.map_smul, ← map_sum,
    Rn.sum_smul_basis]

/-- Negative gradient symbol. -/
def grad : E4 →L[ℝ] W →L[ℝ] Source W := -flat

theorem grad_eq (ξ : E4) (w : W) : grad ξ w = -flat ξ w := by rfl

@[simp] theorem grad_apply (ξ : E4) (w : W) (v : E4) : grad ξ w v = -(⟪ξ, v⟫ • w) := by rfl

/-- Divergence symbol. -/
def div : E4 →L[ℝ] Source W →L[ℝ] W := ContinuousLinearMap.apply ℝ W

@[simp] theorem div_apply (ξ : E4) (a : Source W) : div ξ a = a ξ := by rfl

theorem div_grad (ξ : E4) (w : W) : div ξ (grad ξ w) = -(‖ξ‖ ^ 2 • w) := by
  rw [div_apply, grad_apply, real_inner_self_eq_norm_sq]

section Frame

open scoped Quaternion
open E4 (quat)

private def quaternionProduct : E4 →L[ℝ] E4 →L[ℝ] E4 :=
  let L := quat.toContinuousLinearEquiv.toContinuousLinearMap
  let R := quat.symm.toContinuousLinearEquiv.toContinuousLinearMap
  (ContinuousLinearMap.compL ℝ E4 ℍ E4 R).comp
    ((ContinuousLinearMap.mul ℝ ℍ).bilinearComp L L)

private theorem quaternionProduct_eq (x y : E4) : quat (quaternionProduct x y) = quat x * quat y :=
  quat.apply_symm_apply _

private theorem norm_quaternionProduct (x y : E4) : ‖quaternionProduct x y‖ = ‖x‖ * ‖y‖ := by
  rw [← quat.norm_map, quaternionProduct_eq, norm_mul, quat.norm_map, quat.norm_map]

private theorem inner_quaternionProduct (x y z : E4) :
    ⟪quaternionProduct x y, quaternionProduct x z⟫ = ‖x‖ ^ 2 * ⟪y, z⟫ := by
  simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← map_add, norm_quaternionProduct]
  ring

private theorem quaternionProduct_e0 (x : E4) : quaternionProduct x E4.e0 = x := by
  apply quat.injective
  have h : quat E4.e0 = 1 := by ext <;> simp
  rw [quaternionProduct_eq, h, mul_one]

private theorem quaternionProduct_surjective {x : E4} (hx : x ≠ 0) : Function.Surjective
    (quaternionProduct x) := by
  intro z
  refine ⟨quat.symm ((quat x)⁻¹ * quat z), quat.injective ?_⟩
  rw [quaternionProduct_eq, quat.apply_symm_apply, mul_inv_cancel_left₀]
  simpa using hx

/-- The hyperkähler frames producing self-dual coordinates. -/
def complexStructure (i : Fin 3) : E4 →L[ℝ] E4 :=
  quaternionProduct.flip (E4.basis i.succ)

private theorem complexStructure_eq (i : Fin 3) (x : E4) :
    complexStructure i x = quaternionProduct x (E4.basis i.succ) := rfl

theorem quat_complexStructure (i : Fin 3) (x : E4) :
    quat (complexStructure i x) = quat x * quat (E4.basis i.succ) := by rw [complexStructure_eq, quaternionProduct_eq]

theorem complexStructure_zero (x : E4) : complexStructure 0 x = E4.mk (-x 1) (x 0) (-x 3) (x 2) := by
  apply quat.injective
  rw [quat_complexStructure]
  ext <;> simp

theorem complexStructure_one (x : E4) : complexStructure 1 x = E4.mk (-x 2) (x 3) (x 0) (-x 1) := by
  apply quat.injective
  rw [quat_complexStructure]
  ext <;> simp

theorem complexStructure_two (x : E4) : complexStructure 2 x = E4.mk (-x 3) (-x 2) (x 1) (x 0) := by
  apply quat.injective
  rw [quat_complexStructure]
  ext <;> simp

theorem complexStructure_e0 (i : Fin 3) : complexStructure i E4.e0 = E4.basis i.succ := by
  apply quat.injective
  have h : quat E4.e0 = 1 := by ext <;> simp
  rw [quat_complexStructure, h, one_mul]

theorem inner_complexStructure_complexStructure (x : E4) (i j : Fin 3) :
    ⟪complexStructure i x, complexStructure j x⟫ = if i = j then ‖x‖ ^ 2 else 0 := by
  rw [complexStructure_eq, complexStructure_eq, inner_quaternionProduct, E4.basis, Rn.basis_inner]
  simp

@[simp] theorem inner_complexStructure_left (x : E4) (i : Fin 3) : ⟪complexStructure i x, x⟫ = 0 := by
  calc
    _ = ⟪quaternionProduct x (E4.basis i.succ), quaternionProduct x E4.e0⟫ := by rw [complexStructure_eq, quaternionProduct_e0]
    _ = 0 := by simp [inner_quaternionProduct]

@[simp] theorem inner_complexStructure_right (x : E4) (i : Fin 3) : ⟪x, complexStructure i x⟫ = 0 := by
  rw [real_inner_comm, inner_complexStructure_left]

theorem sum_inner_complexStructure_smul (x v : E4) :
    ⟪x, v⟫ • x + ∑ i, ⟪complexStructure i x, v⟫ • complexStructure i x = ‖x‖ ^ 2 • v := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  calc
    _ = ∑ k, ⟪quaternionProduct x (E4.basis k), v⟫ • quaternionProduct x (E4.basis k) := by
      simp only [complexStructure_eq]
      symm
      rw [Fin.sum_univ_succ, quaternionProduct_e0]
    _ = ‖x‖ ^ 2 • v := by
      obtain ⟨y, rfl⟩ := quaternionProduct_surjective hx v
      simp only [inner_quaternionProduct, E4.basis, Rn.basis_inner, mul_smul, ← Finset.smul_sum,
        ← (quaternionProduct x).map_smul, ← map_sum, Rn.sum_smul_basis]

end Frame

private def selfDualPart (ξ : E4) : Source W →L[ℝ] DualityComponents W :=
  DualityComponents.piL fun i => div (complexStructure i ξ)

private theorem selfDualPart_apply (ξ : E4) (a : Source W) (i : Fin 3) :
    selfDualPart ξ a i = a (complexStructure i ξ) := by
  rw [selfDualPart, DualityComponents.piL_apply, div_apply]

private def linearSymbol : E4 →ₗ[ℝ] Source W →L[ℝ] Target W where
  toFun ξ := (selfDualPart ξ).prod (div ξ)
  map_add' x y := by ext <;> simp [selfDualPart_apply]
  map_smul' r x := by ext <;> simp [selfDualPart_apply]

/-- Principal symbol of self-dual differential plus divergence. -/
def symbol : E4 →L[ℝ] Source W →L[ℝ] Target W :=
  linearSymbol.toContinuousLinearMap

private theorem symbol_def (ξ : E4) (a : Source W) :
    symbol ξ a = (selfDualPart ξ a, div ξ a) := rfl

@[simp] theorem symbol_fst (ξ : E4) (a : Source W) (i : Fin 3) :
    (symbol ξ a).1 i = a (complexStructure i ξ) := by
  rw [symbol_def, selfDualPart_apply]

@[simp] theorem symbol_snd (ξ : E4) (a : Source W) :
    (symbol ξ a).2 = a ξ := by
  rw [symbol_def, div_apply]

private def dualAux (ξ : E4) : Target W →L[ℝ] Source W :=
  -(((flat ξ).comp (ContinuousLinearMap.snd ℝ (DualityComponents W) W)) +
    ∑ i, (flat (complexStructure i ξ)).comp ((DualityComponents.proj i).comp (ContinuousLinearMap.fst ℝ (DualityComponents W) W)))

private theorem dualAux_eq (ξ : E4) (b : Target W) :
    dualAux ξ b = -(flat ξ b.2 + ∑ i, flat (complexStructure i ξ) (b.1 i)) := by
  simp [dualAux, sum_apply]

private def dualLM : E4 →ₗ[ℝ] Target W →L[ℝ] Source W where
  toFun := dualAux
  map_add' x y := by
    refine ContinuousLinearMap.ext fun b => ?_
    simp only [add_apply, dualAux_eq, map_add, Finset.sum_add_distrib]
    abel
  map_smul' r x := by
    refine ContinuousLinearMap.ext fun b => ?_
    simp only [RingHom.id_apply, smul_apply, dualAux_eq, map_smul, smul_neg,
      smul_add, Finset.smul_sum]

/-- Negative adjoint symbol (the formal adjoint operator has symbol this). -/
def dual : E4 →L[ℝ] Target W →L[ℝ] Source W :=
  dualLM.toContinuousLinearMap

theorem dual_eq (ξ : E4) (b : Target W) :
    dual ξ b = -(flat ξ b.2 + ∑ i, flat (complexStructure i ξ) (b.1 i)) :=
  dualAux_eq ξ b

theorem dual_apply (ξ : E4) (b : Target W) (v : E4) :
    dual ξ b v = -(⟪ξ, v⟫ • b.2 + ∑ i, ⟪complexStructure i ξ, v⟫ • b.1 i) := by
  simp only [dual_eq, neg_apply, add_apply, sum_apply, flat_apply]

theorem dual_snd (ξ : E4) (w : W) : dual ξ (0,w) = grad ξ w := by
  simp [dual_eq, grad_eq]

theorem dual_symbol (ξ : E4) (a : Source W) :
    dual ξ (symbol ξ a) = -(‖ξ‖ ^ 2 • a) := by
  ext v
  simp only [dual_apply, symbol_snd, symbol_fst, neg_apply, smul_apply,
    ← a.map_smul, ← map_sum, ← map_add, sum_inner_complexStructure_smul]

theorem symbol_dual (ξ : E4) (b : Target W) :
    symbol ξ (dual ξ b) = -(‖ξ‖ ^ 2 • b) := by
  ext
  · simp [dual_apply, inner_complexStructure_complexStructure, ite_smul]
  · simp [dual_apply]

theorem symbol_flat (ξ : E4) (w : W) :
    symbol ξ (flat ξ w) = (0, ‖ξ‖ ^ 2 • w) := by
  ext <;> simp

theorem symbol_injective {ξ : E4} (hξ : ξ ≠ 0) :
    Function.Injective (symbol (W := W) ξ) := by
  intro a b h
  apply smul_right_injective _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ))
  rw [← neg_inj, ← dual_symbol, ← dual_symbol, h]

theorem symbol_surjective {ξ : E4} (hξ : ξ ≠ 0) :
    Function.Surjective (symbol (W := W) ξ) := by
  intro b
  refine ⟨(‖ξ‖ ^ 2)⁻¹ • -(dual ξ b), ?_⟩
  rw [map_smul, map_neg, symbol_dual, neg_neg,
    inv_smul_smul₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ))]

end Yamabe.AntiSelfDual

end

end OAI

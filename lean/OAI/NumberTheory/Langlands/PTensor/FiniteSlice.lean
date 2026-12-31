module

public import OAI.NumberTheory.Langlands.PTensor.Map
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Tensoring with a finite-dimensional coefficient
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.PTensor

open Module
open ContinuousLinearMap (smulRightL)

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- Slices along the first factor. -/
def leftSlice : (E →L[𝕜] 𝕜) →L[𝕜] E ⊗π[𝕜] F →L[𝕜] F :=
  (lift ((smulRightL 𝕜 _ _).comp (ContinuousLinearMap.apply 𝕜 𝕜))).flip

@[simp] lemma leftSlice_tmul (l : E →L[𝕜] 𝕜) (x : E) (y : F) :
    leftSlice l (x ⊗πₜ[𝕜] y) = l x • y := by simp [leftSlice]

lemma leftSlice_map
    {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [CompleteSpace F']
    (l : E' →L[𝕜] 𝕜) (f : E →L[𝕜] E') (g : F →L[𝕜] F') (t) :
    leftSlice l (map f g t) = g (leftSlice (l.comp f) t) := by
  induction t with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | tmul => simp
  | add _ _ hx hy => simp [hx,hy]

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E]
  {ι : Type*} (b : Basis ι 𝕜 E)

/-- Basis coefficient. -/
def coeff (i : ι) : E →L[𝕜] 𝕜 := (b.coord i).toContinuousLinearMap

lemma coeff_apply (i : ι) (x : E) :
    coeff b i x = b.repr x i := rfl

variable [Fintype ι]

lemma sum_coeff (l : E →L[𝕜] 𝕜) :
    ∑ i, l (b i) • coeff b i = l := by
  ext x
  calc
    _ = l (∑ i, b.repr x i • b i) := by simp [-Basis.sum_repr, coeff_apply, mul_comm]
    _ = l x := congrArg l (b.sum_repr _)

lemma sum_leftSlice (t : E ⊗π[𝕜] F) :
    ∑ i, b i ⊗πₜ[𝕜] leftSlice (coeff b i) t = t := by
  induction t with
  | closed => exact isClosed_eq (by fun_prop) continuous_id'
  | add _ _ hx hy => simp [Finset.sum_add_distrib,hx,hy]
  | tmul x y =>
    calc
      _ = (∑ i, b.repr x i • b i) ⊗πₜ[𝕜] y := by simp [-Basis.sum_repr, coeff_apply]
      _ = _ := by rw [b.sum_repr]

lemma leftSlice_ext {s t : E ⊗π[𝕜] F}
    (h : ∀ l, leftSlice l s = leftSlice l t) : s = t := by
  rw [← sum_leftSlice (finBasis 𝕜 E) s]
  simp_rw [h]
  exact sum_leftSlice _ _

lemma leftSlice_reconstruct (h : (E →L[𝕜] 𝕜) →ₗ[𝕜] F) (l : E →L[𝕜] 𝕜) :
    leftSlice l (∑ i, b i ⊗πₜ[𝕜] h (coeff b i)) = h l := by
  rw [map_sum]
  simp only [leftSlice_tmul, ← map_smul, ← map_sum]
  rw [sum_coeff]

variable (𝕜 E F)

/-- If `E` is finite dimensional, `E ⊗π F` is just linear maps from `E∨` to `F`. -/
def leftSliceEquiv :
    E ⊗π[𝕜] F ≃L[𝕜] ((E →L[𝕜] 𝕜) →L[𝕜] F) :=
  let b := finBasis 𝕜 E
  ContinuousLinearEquiv.equivOfInverse' leftSlice.flip
    (∑ i, (tmul 𝕜 (b i)).comp (ContinuousLinearMap.apply 𝕜 F (coeff b i)))
    (by
      ext h l
      simpa using leftSlice_reconstruct b h.toLinearMap l)
    (ContinuousLinearMap.ext fun t => by simpa using sum_leftSlice b t)

variable {𝕜 E F}

@[simp] lemma leftSliceEquiv_apply (t l) :
    leftSliceEquiv 𝕜 E F t l = leftSlice l t := rfl

@[simp] lemma leftSliceEquiv_symm (h l) :
    leftSlice l ((leftSliceEquiv 𝕜 E F).symm h) = h l := by
  rw [← leftSliceEquiv_apply]
  simp

/-- Algebraic induction with finite left coefficient. -/
@[elab_as_elim]
lemma leftInduction {P : E ⊗π[𝕜] F → Prop} (t)
    (tmul : ∀ x y, P (x ⊗πₜ[𝕜] y)) (add : ∀ x y, P x → P y → P (x+y)) : P t := by
  rw [← sum_leftSlice (finBasis 𝕜 E) t]
  exact Finset.sum_induction _ P add (by simpa using tmul 0 0) (fun i _ => tmul ..)

open scoped TensorProduct

lemma sum_leftSlice_ofTensor (t : E ⊗[𝕜] F) :
    ∑ i, b i ⊗ₜ[𝕜] leftSlice (coeff b i) (ofTensor t) = t := by
  induction t with
  | add _ _ hx hy => simp [TensorProduct.tmul_add,Finset.sum_add_distrib,hx,hy]
  | tmul x y =>
    simp only [ofTensor_tmul, leftSlice_tmul, coeff_apply, TensorProduct.tmul_smul]
    simp only [TensorProduct.smul_tmul', ← TensorProduct.sum_tmul, Basis.sum_repr]

variable (𝕜 E F)

/-- With finite dimensional left coefficient, no completion is needed. -/
def ofTensorLeft : E ⊗[𝕜] F ≃ₗ[𝕜] E ⊗π[𝕜] F where
  __ := ofTensor
  invFun t :=
    let b := finBasis 𝕜 E
    ∑ i, b i ⊗ₜ[𝕜] leftSlice (coeff b i) t
  left_inv := sum_leftSlice_ofTensor _
  right_inv t := by dsimp; simp [sum_leftSlice]

variable {𝕜 E F}

@[simp] lemma ofTensorLeft_apply (t) : ofTensorLeft 𝕜 E F t = ofTensor t := rfl

@[simp] lemma ofTensorLeft_symm_tmul (x : E) (y : F) :
    (ofTensorLeft 𝕜 E F).symm (x ⊗πₜ[𝕜] y) = x ⊗ₜ[𝕜] y := by
  rw [← ofTensor_tmul, ← ofTensorLeft_apply, LinearEquiv.symm_apply_apply]

variable (𝕜 E F)

omit [CompleteSpace F] in
instance [FiniteDimensional 𝕜 F] : FiniteDimensional 𝕜 (E ⊗π[𝕜] F) := by
  have := FiniteDimensional.complete 𝕜 F
  exact LinearEquiv.finiteDimensional (V := (E →L[𝕜] 𝕜) →L[𝕜] F)
    (leftSliceEquiv 𝕜 E F).toLinearEquiv.symm

end OAI.NumberTheory.Langlands.PTensor

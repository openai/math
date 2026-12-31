module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Completed Hilbert tensor product

`HTensor 𝕜 E F` is the completion of `E ⊗[𝕜] F` for the inner product tensor norm. Main API:
* `HTensor.tmul 𝕜`: canonical bilinear map; `ofTensor`: inclusion of algebraic tensor.
* `induction_on`, `ext`, `inner_ext`: density of finite sums of pure tensors.
* `extend`: universal property of completion.
* `map`, `mapL`: linear functoriality.
-/

noncomputable section
public section

open UniformSpace
open scoped TensorProduct

namespace OAI.NumberTheory.Langlands

variable (𝕜 E F : Type*) [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Completed Hilbert tensor product. -/
def HTensor := Completion (E ⊗[𝕜] F)

namespace HTensor

@[inherit_doc] scoped notation:100 E:100 " ⊗₂[" 𝕜 "] " F:101 => HTensor 𝕜 E F

@[no_expose] instance : NormedAddCommGroup (E ⊗₂[𝕜] F) :=
  inferInstanceAs (NormedAddCommGroup (Completion _))

@[no_expose] instance : InnerProductSpace 𝕜 (E ⊗₂[𝕜] F) :=
  inferInstanceAs (InnerProductSpace 𝕜 (Completion _))

instance : CompleteSpace (E ⊗₂[𝕜] F) :=
  inferInstanceAs (CompleteSpace (Completion _))

variable {𝕜 E F}

/-- Inclusion of algebraic tensor product. -/
def ofTensor : E ⊗[𝕜] F →ₗᵢ[𝕜] E ⊗₂[𝕜] F where
  toLinearMap := Completion.toComplL.toLinearMap
  norm_map' := Completion.norm_coe

variable (𝕜 E F) in
lemma denseRange_ofTensor : DenseRange (ofTensor (𝕜 := 𝕜) (E := E) (F := F)) :=
  Completion.denseRange_coe

section

variable (𝕜)

/-- Canonical bilinear map. -/
def tmul : E →L[𝕜] F →L[𝕜] E ⊗₂[𝕜] F :=
  ((TensorProduct.mk 𝕜 E F).compr₂ ofTensor.toLinearMap).mkContinuous₂ 1 fun x y => by
    change ‖ofTensor (x ⊗ₜ[𝕜] y)‖ ≤ _
    simp

@[inherit_doc] scoped notation:100 x:100 " ⊗₂ₜ[" 𝕜 "] " y:101 => tmul 𝕜 x y

@[simp] lemma ofTensor_tmul (x : E) (y : F) :
    ofTensor (x ⊗ₜ[𝕜] y) = x ⊗₂ₜ[𝕜] y := by rfl

@[simp] lemma inner_tmul (x x' : E) (y y' : F) :
    inner 𝕜 (x ⊗₂ₜ[𝕜] y) (x' ⊗₂ₜ[𝕜] y') = inner 𝕜 x x' * inner 𝕜 y y' := by
  simp [← ofTensor_tmul]

@[simp] lemma norm_tmul (x : E) (y : F) : ‖x ⊗₂ₜ[𝕜] y‖ = ‖x‖ * ‖y‖ := by
  simp [← ofTensor_tmul]

end

@[elab_as_elim, induction_eliminator]
protected lemma induction_on {motive : E ⊗₂[𝕜] F → Prop} (t : E ⊗₂[𝕜] F)
    (closed : IsClosed {t | motive t})
    (tmul : ∀ x y, motive (x ⊗₂ₜ[𝕜] y))
    (add : ∀ s t, motive s → motive t → motive (s + t)) :
    motive t := by
  refine (denseRange_ofTensor _ _ _).induction_on t closed ?_
  intro s
  induction s with
  | tmul x y => rw [ofTensor_tmul]; exact tmul _ _
  | add s t hs ht => rw [map_add]; exact add _ _ hs ht

section

variable {𝕜' G : Type*} [NontriviallyNormedField 𝕜']
  {σ : 𝕜 →+* 𝕜'}
  [SeminormedAddCommGroup G] [NormedSpace 𝕜' G]

@[ext]
lemma ext [T0Space G] {f g : E ⊗₂[𝕜] F →SL[σ] G}
    (h : ∀ x y, f (x ⊗₂ₜ[𝕜] y) = g (x ⊗₂ₜ[𝕜] y)) : f = g := by
  apply ContinuousLinearMap.ext
  intro t
  induction t with
  | closed => exact isClosed_eq f.continuous g.continuous
  | tmul => exact h _ _
  | add s t hs ht => rw [map_add, map_add, hs, ht]

variable [CompleteSpace G] [T0Space G]

/-- Universal property of completion. -/
def extend (f : E ⊗[𝕜] F →SL[σ] G) : E ⊗₂[𝕜] F →SL[σ] G :=
  f.extend ofTensor.toContinuousLinearMap

@[simp] lemma extend_ofTensor (f : E ⊗[𝕜] F →SL[σ] G) (t : E ⊗[𝕜] F) :
    extend f (ofTensor t) = f t :=
  f.extend_eq (e := ofTensor.toContinuousLinearMap)
    (denseRange_ofTensor 𝕜 E F) ofTensor.isometry.isUniformInducing t

@[simp] lemma extend_tmul (f : E ⊗[𝕜] F →SL[σ] G) (x : E) (y : F) :
    extend f (x ⊗₂ₜ[𝕜] y) = f (x ⊗ₜ[𝕜] y) := by
  rw [← ofTensor_tmul, extend_ofTensor]

lemma norm_extend_le [RingHomIsometric σ] (f : E ⊗[𝕜] F →SL[σ] G) :
    ‖extend f‖ ≤ ‖f‖ := by
  apply (extend f).opNorm_le_bound (norm_nonneg _)
  intro t
  refine (denseRange_ofTensor 𝕜 E F).induction_on t ?_ ?_
  · exact isClosed_le (extend f).continuous.norm (continuous_const.mul continuous_norm)
  · intro s
    rw [extend_ofTensor, LinearIsometry.norm_map]
    exact f.le_opNorm s

end

lemma inner_ext {s t : E ⊗₂[𝕜] F}
    (h : ∀ x y, inner 𝕜 (x ⊗₂ₜ[𝕜] y) s = inner 𝕜 (x ⊗₂ₜ[𝕜] y) t) :
    s = t := by
  have h' : (innerSL 𝕜).flip s = (innerSL 𝕜).flip t := ext h
  exact ext_inner_left 𝕜 fun u => DFunLike.congr_fun h' u

variable {E₂ F₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
    [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂]
  {E₃ F₃ : Type*} [NormedAddCommGroup E₃] [InnerProductSpace 𝕜 E₃]
    [NormedAddCommGroup F₃] [InnerProductSpace 𝕜 F₃]

/-- Map induced on completed Hilbert tensor products. -/
def map (f : E →L[𝕜] E₂) (g : F →L[𝕜] F₂) : E ⊗₂[𝕜] F →L[𝕜] E₂ ⊗₂[𝕜] F₂ :=
  extend (ofTensor.toContinuousLinearMap.comp (TensorProduct.mapL f g))

@[simp] lemma map_tmul (f : E →L[𝕜] E₂) (g : F →L[𝕜] F₂) (x : E) (y : F) :
    map f g (x ⊗₂ₜ[𝕜] y) = f x ⊗₂ₜ[𝕜] g y := by
  simp [map]

lemma norm_map_le (f : E →L[𝕜] E₂) (g : F →L[𝕜] F₂) :
    ‖map f g‖ ≤ ‖f‖ * ‖g‖ := by
  grw [map, norm_extend_le, ContinuousLinearMap.opNorm_comp_le,
    LinearIsometry.norm_toContinuousLinearMap_le, one_mul, TensorProduct.norm_mapL_le]

variable (𝕜 E F) in
@[simp] lemma map_id :
    map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.id 𝕜 F) = .id 𝕜 _ := by
  ext; simp

lemma map_comp
    (f : E₂ →L[𝕜] E₃) (g : F₂ →L[𝕜] F₃) (f' : E →L[𝕜] E₂) (g' : F →L[𝕜] F₂) :
    map (f.comp f') (g.comp g') = (map f g).comp (map f' g') := by
  ext; simp

/-- `map` as a continuous bilinear map. -/
def mapL : (E →L[𝕜] E₂) →L[𝕜] (F →L[𝕜] F₂) →L[𝕜]
    (E ⊗₂[𝕜] F →L[𝕜] E₂ ⊗₂[𝕜] F₂) :=
  (LinearMap.mk₂ 𝕜 map
    (by intros; ext; simp)
    (by intros; ext; simp)
    (by intros; ext; simp)
    (by intros; ext; simp)).mkContinuous₂ 1 fun f g => by
      rw [one_mul]; exact norm_map_le f g

@[simp] lemma mapL_apply (f : E →L[𝕜] E₂) (g : F →L[𝕜] F₂) :
    mapL f g = map f g := by rfl

lemma map_ofTensor (f : E →L[𝕜] E₂) (g : F →L[𝕜] F₂) (t : TensorProduct 𝕜 E F) :
    map f g (ofTensor t) = ofTensor (TensorProduct.map f.toLinearMap g.toLinearMap t) := by
  induction t <;> simp [*]

end OAI.NumberTheory.Langlands.HTensor

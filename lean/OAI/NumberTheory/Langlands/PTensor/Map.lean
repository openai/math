module

public import OAI.NumberTheory.Langlands.PTensor.NuclearBasic

/-!
# Functoriality and symmetry
-/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.PTensor

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

section Map

variable {𝕜₂ 𝕜₃ : Type*} [NontriviallyNormedField 𝕜₂] [NontriviallyNormedField 𝕜₃]
  {σ : 𝕜 →+* 𝕜₂} {τ : 𝕜₂ →+* 𝕜₃}
  [RingHomIsometric σ] [RingHomIsometric τ]
  {E₂ F₂ : Type*} [SeminormedAddCommGroup E₂] [NormedSpace 𝕜₂ E₂]
    [SeminormedAddCommGroup F₂] [NormedSpace 𝕜₂ F₂]
  {E₃ F₃ : Type*} [SeminormedAddCommGroup E₃] [NormedSpace 𝕜₃ E₃]
    [SeminormedAddCommGroup F₃] [NormedSpace 𝕜₃ F₃]

/-- Map induced on completed projective tensor products. -/
def map (f : E →SL[σ] E₂) (g : F →SL[σ] F₂) : E ⊗π[𝕜] F →SL[σ] E₂ ⊗π[𝕜₂] F₂ :=
  lift ((tmul 𝕜₂).bilinearComp f g)

@[simp] lemma map_tmul (f : E →SL[σ] E₂) (g : F →SL[σ] F₂) (x : E) (y : F) :
    map f g (x ⊗πₜ[𝕜] y) = f x ⊗πₜ[𝕜₂] g y := by
  simp [map]

lemma norm_map_le (f : E →SL[σ] E₂) (g : F →SL[σ] F₂) :
    ‖map f g‖ ≤ ‖f‖ * ‖g‖ := by
  refine opNorm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun x y => ?_
  rw [map_tmul]
  calc
    _ ≤ ‖f x‖ * ‖g y‖ := norm_tmul_le _ _ _
    _ ≤ (‖f‖ * ‖x‖) * (‖g‖ * ‖y‖) := mul_le_mul
      (f.le_opNorm _) (g.le_opNorm _) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ac_rfl

variable (𝕜 E F) in
@[simp] lemma map_id :
    map (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.id 𝕜 F) = .id 𝕜 _ := by
  ext; simp

lemma map_comp {ρ : 𝕜 →+* 𝕜₃} [RingHomCompTriple σ τ ρ] [RingHomIsometric ρ]
    (f : E₂ →SL[τ] E₃) (g : F₂ →SL[τ] F₃) (f' : E →SL[σ] E₂) (g' : F →SL[σ] F₂) :
    map (f.comp f') (g.comp g') = (map f g).comp (map f' g') := by
  ext; simp

/-- `map` as a continuous bilinear map. -/
def mapL : (E →SL[σ] E₂) →L[𝕜₂] (F →SL[σ] F₂) →L[𝕜₂]
    (E ⊗π[𝕜] F →SL[σ] E₂ ⊗π[𝕜₂] F₂) :=
  (LinearMap.mk₂ 𝕜₂ map
    (by intros; ext; simp)
    (by intros; ext; simp)
    (by intros; ext; simp)
    (by intros; ext; simp)).mkContinuous₂ 1 fun f g => by
      rw [one_mul]; exact norm_map_le f g

@[simp] lemma mapL_apply (f : E →SL[σ] E₂) (g : F →SL[σ] F₂) :
    mapL f g = map f g := by rfl

lemma map_ofTensor (f : E →SL[σ] E₂) (g : F →SL[σ] F₂) (t : TensorProduct 𝕜 E F) :
    map f g (ofTensor t) = ofTensor (TensorProduct.map f.toLinearMap g.toLinearMap t) := by
  induction t <;> simp [*]

end Map

/-- Auxiliary constructor of isometric equivalences from a pair of inverse contractions. -/
@[expose]
def isoOfInverses (f : E →L[𝕜] F) (g : F →L[𝕜] E)
    (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1)
    (h : g.comp f = .id _ _) (h' : f.comp g = .id _ _) : E ≃ₗᵢ[𝕜] F :=
  .ofBounds {
    f.toLinearMap with
    invFun := g
    left_inv x := DFunLike.congr_fun h x
    right_inv y := DFunLike.congr_fun h' y
  } (fun x => by simpa using! f.le_of_opNorm_le hf x)
    (fun y => by simpa using! g.le_of_opNorm_le hg y)

variable (𝕜 E F) in
/-- The canonical symmetry. -/
def comm : E ⊗π[𝕜] F ≃ₗᵢ[𝕜] F ⊗π[𝕜] E :=
  isoOfInverses (lift (tmul 𝕜).flip) (lift (tmul 𝕜).flip)
    (by rw [norm_lift, ContinuousLinearMap.opNorm_flip]; exact norm_tmul_le_one _ _ _)
    (by rw [norm_lift, ContinuousLinearMap.opNorm_flip]; exact norm_tmul_le_one _ _ _)
    (by ext; simp) (by ext; simp)

variable (𝕜) in
@[simp] lemma comm_tmul (x : E) (y : F) : comm 𝕜 E F (x ⊗πₜ[𝕜] y) = y ⊗πₜ[𝕜] x := by
  change lift (tmul 𝕜).flip (x ⊗πₜ[𝕜] y) = _
  simp

variable (𝕜 E F) in
@[simp] lemma symm_comm : (comm 𝕜 E F).symm = comm 𝕜 F E := by rfl

@[simp] lemma comm_comm (t : E ⊗π[𝕜] F) : comm 𝕜 F E (comm 𝕜 E F t) = t := by
  rw [← symm_comm 𝕜 E F]
  exact LinearIsometryEquiv.symm_apply_apply _ _

lemma comm_map {𝕜' : Type*} [NontriviallyNormedField 𝕜'] {σ : 𝕜 →+* 𝕜'} [RingHomIsometric σ]
    {E' F' : Type*} [SeminormedAddCommGroup E'] [NormedSpace 𝕜' E']
    [SeminormedAddCommGroup F'] [NormedSpace 𝕜' F']
    (f : E →SL[σ] E') (g : F →SL[σ] F') (t : E ⊗π[𝕜] F) :
    comm 𝕜' E' F' (map f g t) = map g f (comm 𝕜 E F t) := by
  induction t with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | tmul => simp
  | add s t hs ht => simp [hs, ht]

lemma comm_ofTensor (t : TensorProduct 𝕜 E F) :
    comm 𝕜 E F (ofTensor t) = ofTensor (TensorProduct.comm _ _ _ t) := by
  induction t <;> simp [*]

end OAI.NumberTheory.Langlands.PTensor

module

public import OAI.NumberTheory.Langlands.NuclearConstruction
public import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Universal property of the completed projective tensor product

`PTensor.tmul` is universal among bounded bilinear maps into Banach spaces: see `lift` and
`liftEquiv`, which also cover semilinear variants. Maps out of the completion are
determined by values on pure tensors (`induction_on`, `ext`).
-/

noncomputable section
public section

open scoped TensorProduct

namespace OAI.NumberTheory.Langlands.PTensor

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

section TMul

variable (𝕜)

/-- Canonical bilinear map into the completed projective tensor product. -/
def tmul : E →L[𝕜] F →L[𝕜] E ⊗π[𝕜] F :=
  ((TensorProduct.mk 𝕜 E F).compr₂ ofTensor).mkContinuous₂ 1 fun x y => by
    rw [one_mul]
    change ‖ofTensor (x ⊗ₜ[𝕜] y)‖ ≤ _
    rw [norm_ofTensor]
    exact csInf_le (costs_bddBelow _) (tmul_mem_costs x y)

@[inherit_doc] scoped notation:100 x:100 " ⊗πₜ[" 𝕜 "] " y:101 => tmul 𝕜 x y

@[simp] lemma ofTensor_tmul (x : E) (y : F) :
    ofTensor (x ⊗ₜ[𝕜] y) = x ⊗πₜ[𝕜] y := by rfl

lemma norm_tmul_le (x : E) (y : F) : ‖x ⊗πₜ[𝕜] y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [← ofTensor_tmul, norm_ofTensor]
  exact csInf_le (costs_bddBelow _) (tmul_mem_costs x y)

variable (E F) in
lemma norm_tmul_le_one : ‖tmul 𝕜 (E := E) (F := F)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun x y => by
    rw [one_mul]; exact norm_tmul_le _ _ _

end TMul

@[elab_as_elim, induction_eliminator]
protected lemma induction_on {motive : E ⊗π[𝕜] F → Prop} (t : E ⊗π[𝕜] F)
    (closed : IsClosed {t | motive t})
    (tmul : ∀ x y, motive (x ⊗πₜ[𝕜] y))
    (add : ∀ s t, motive s → motive t → motive (s + t)) :
    motive t := by
  refine (denseRange_ofTensor _ _ _).induction_on t closed ?_
  intro s
  induction s with
  | tmul x y => rw [ofTensor_tmul]; exact tmul _ _
  | add s t hs ht => rw [map_add]; exact add _ _ hs ht

variable {𝕜' G : Type*} [NontriviallyNormedField 𝕜']
  {σ : 𝕜 →+* 𝕜'}
  [SeminormedAddCommGroup G] [NormedSpace 𝕜' G]

@[ext]
lemma ext [T0Space G] {f g : E ⊗π[𝕜] F →SL[σ] G}
    (h : ∀ x y, f (x ⊗πₜ[𝕜] y) = g (x ⊗πₜ[𝕜] y)) : f = g := by
  apply ContinuousLinearMap.ext
  intro t
  induction t with
  | closed => exact isClosed_eq f.continuous g.continuous
  | tmul => exact h _ _
  | add s t hs ht => rw [map_add, map_add, hs, ht]

private lemma le_of_bound
    (f : E ⊗[𝕜] F →ₛₗ[σ] G)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y, ‖f (x ⊗ₜ[𝕜] y)‖ ≤ C * ‖x‖ * ‖y‖)
    (t : E ⊗[𝕜] F) : ‖f t‖ ≤ C * ‖ofTensor t‖ := by
  rw [norm_ofTensor]
  refine le_mul_sInf_costs hC ?_
  rintro _ ⟨m, x, y, rfl, rfl⟩
  rw [map_sum, Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by rw [← mul_assoc]; exact h _ _)

lemma opNorm_le (f : E ⊗π[𝕜] F →SL[σ] G)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y, ‖f (x ⊗πₜ[𝕜] y)‖ ≤ C * ‖x‖ * ‖y‖) :
    ‖f‖ ≤ C := by
  refine f.opNorm_le_bound hC fun t => ?_
  refine (denseRange_ofTensor _ _ _).induction_on t ?_ ?_
  · exact isClosed_le f.continuous.norm (continuous_const.mul continuous_norm)
  · exact le_of_bound (f.toLinearMap.comp ofTensor) hC fun x y => by
      change ‖f (ofTensor _)‖ ≤ _
      rw [ofTensor_tmul]
      exact h _ _

section

private def algLift (b : E →SL[σ] F →SL[σ] G) :
    E ⊗[𝕜] F →ₛₗ[σ] G :=
  TensorProduct.lift {
    toFun := fun x => (b x).toLinearMap
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp
  }

private lemma algLift_tmul (b : E →SL[σ] F →SL[σ] G) (x : E) (y : F) :
    algLift b (x ⊗ₜ[𝕜] y) = b x y := by
  rw [algLift, TensorProduct.lift.tmul]; rfl

variable [CompleteSpace G] [T0Space G]

private abbrev toNormed : NormedAddCommGroup G where
  __ := (inferInstance : SeminormedAddCommGroup G)
  __ := MetricSpace.ofT0PseudoMetricSpace _

/-- Factorization of a (semi)bilinear map through the completed tensor product. -/
def lift [RingHomIsometric σ] (b : E →SL[σ] F →SL[σ] G) : E ⊗π[𝕜] F →SL[σ] G :=
  letI : NormedAddCommGroup G := toNormed
  (algLift b).extendOfNorm ofTensor

variable [RingHomIsometric σ]

@[simp]
lemma lift_tmul (b : E →SL[σ] F →SL[σ] G) (x : E) (y : F) :
    lift b (x ⊗πₜ[𝕜] y) = b x y := by
  rw [← ofTensor_tmul]
  refine Eq.trans ?_ (algLift_tmul b x y)
  let : NormedAddCommGroup G := toNormed
  exact LinearMap.extendOfNorm_eq (f := algLift b) (denseRange_ofTensor _ _ _)
    ⟨‖b‖, le_of_bound _ (norm_nonneg _) (fun x y => by rw [algLift_tmul]; exact b.le_opNorm₂ x y)⟩ _

@[simp]
lemma norm_lift (b : E →SL[σ] F →SL[σ] G) : ‖lift b‖ = ‖b‖ := by
  apply le_antisymm
  · exact opNorm_le _ (norm_nonneg _) fun x y => by rw [lift_tmul]; exact b.le_opNorm₂ x y
  · apply b.opNorm_le_bound₂ (norm_nonneg _)
    intro x y
    rw [← lift_tmul, mul_assoc]
    exact ((lift b).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_tmul_le _ _ _) (norm_nonneg _))

lemma lift_add (b c : E →SL[σ] F →SL[σ] G) : lift (b + c) = lift b + lift c := by
  ext; simp

lemma lift_smul (a : 𝕜') (b : E →SL[σ] F →SL[σ] G) :
    lift (a • b) = a • lift b := by
  ext; simp

end

variable [RingHomIsometric σ]

/-- Precomposition with the canonical bilinear map. -/
def curry (f : E ⊗π[𝕜] F →SL[σ] G) : E →SL[σ] F →SL[σ] G :=
  (ContinuousLinearMap.compSL F _ G (RingHom.id 𝕜) σ f).comp (tmul 𝕜)

@[simp]
lemma curry_apply (f : E ⊗π[𝕜] F →SL[σ] G) (x : E) (y : F) :
    curry f x y = f (x ⊗πₜ[𝕜] y) := by rfl

variable [CompleteSpace G] [T0Space G]

/-- Universal property, as an isometric equivalence. -/
def liftEquiv :
    (E →SL[σ] F →SL[σ] G) ≃ₗᵢ[𝕜'] (E ⊗π[𝕜] F →SL[σ] G) where
  toFun := lift
  invFun := curry
  left_inv f := by ext; simp
  right_inv g := by ext; simp
  map_add' := lift_add
  map_smul' := lift_smul
  norm_map' := norm_lift

@[simp]
lemma liftEquiv_apply (f : E →SL[σ] F →SL[σ] G) : liftEquiv f = lift f := by rfl

@[simp]
lemma liftEquiv_symm_apply (f : E ⊗π[𝕜] F →SL[σ] G) : liftEquiv.symm f = curry f := by rfl

end OAI.NumberTheory.Langlands.PTensor

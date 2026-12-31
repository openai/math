module

public import OAI.NumberTheory.Langlands.PTensor.Map
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Normed.Operator.Completeness

/-!
# Pairing and rebracketing completed projective tensor products
-/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.PTensor

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H : Type*} [SeminormedAddCommGroup H] [NormedSpace 𝕜 H]
  {E' : Type*} [SeminormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {F' : Type*} [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F']

open ContinuousLinearMap

/-- External tensor product of bilinear maps. -/
def zip (f : E →L[𝕜] E' →L[𝕜] G) (g : F →L[𝕜] F' →L[𝕜] H) :
    E ⊗π[𝕜] F →L[𝕜] E' ⊗π[𝕜] F' →L[𝕜] G ⊗π[𝕜] H :=
  lift (mapL.bilinearComp f g)

lemma zip_tmul (f : E →L[𝕜] E' →L[𝕜] G) (g : F →L[𝕜] F' →L[𝕜] H)
    (x : E) (y : F) : zip f g (x ⊗πₜ[𝕜] y) = map (f x) (g y) := by
  unfold zip
  rw [lift_tmul, bilinearComp_apply, mapL_apply]

@[simp]
lemma zip_tmul_tmul (f : E →L[𝕜] E' →L[𝕜] G) (g : F →L[𝕜] F' →L[𝕜] H)
    (x : E) (y : F) (x' : E') (y' : F') :
    zip f g (x ⊗πₜ[𝕜] y) (x' ⊗πₜ[𝕜] y') = f x x' ⊗πₜ[𝕜] g y y' := by
  rw [zip_tmul, map_tmul]

lemma norm_zip_le (f : E →L[𝕜] E' →L[𝕜] G) (g : F →L[𝕜] F' →L[𝕜] H) :
    ‖zip f g‖ ≤ ‖f‖ * ‖g‖ := by
  refine opNorm_le _ (mul_nonneg (norm_nonneg f) (norm_nonneg g)) fun x y => ?_
  rw [zip_tmul]
  calc
    _ ≤ ‖f x‖ * ‖g y‖ := norm_map_le _ _
    _ ≤ (‖f‖ * ‖x‖) * (‖g‖ * ‖y‖) := mul_le_mul
      (f.le_opNorm _) (g.le_opNorm _) (norm_nonneg (g y)) (mul_nonneg (norm_nonneg f) (norm_nonneg _))
    _ = _ := by ac_rfl

section Unit

variable [CompleteSpace E] [T0Space E]

private def lidMap : 𝕜 ⊗π[𝕜] E →L[𝕜] E :=
  lift (lsmul 𝕜 𝕜)

private lemma lidMap_tmul (c : 𝕜) (x : E) :
    lidMap (c ⊗πₜ[𝕜] x) = c • x := by
  simp [lidMap]

variable (𝕜 E) in
/-- Unitor on the left. -/
def lid : 𝕜 ⊗π[𝕜] E ≃ₗᵢ[𝕜] E :=
  isoOfInverses lidMap (tmul 𝕜 1)
    (opNorm_le _ zero_le_one fun c x => by rw [lidMap_tmul, norm_smul, one_mul])
    ((tmul 𝕜 1).opNorm_le_bound zero_le_one fun x => by
      simpa using norm_tmul_le 𝕜 (1 : 𝕜) x)
    (by
      ext c x
      simp only [comp_apply, id_apply, lidMap_tmul, map_smul]
      rw [← smul_apply, ← map_smul]
      simp)
    (by ext; simp [lidMap_tmul])

variable (𝕜) in
@[simp] lemma lid_tmul (c : 𝕜) (x : E) : lid 𝕜 E (c ⊗πₜ[𝕜] x) = c • x :=
  lidMap_tmul c x

variable (𝕜) in
@[simp] lemma lid_symm_apply (x : E) : (lid 𝕜 E).symm x = (1 : 𝕜) ⊗πₜ[𝕜] x := by rfl

variable (𝕜 E) in
/-- Unitor on the right. -/
def rid : E ⊗π[𝕜] 𝕜 ≃ₗᵢ[𝕜] E :=
  (comm 𝕜 E 𝕜).trans (lid 𝕜 E)

variable (𝕜) in
@[simp] lemma rid_tmul (x : E) (c : 𝕜) : rid 𝕜 E (x ⊗πₜ[𝕜] c) = c • x := by
  simp [rid]

variable (𝕜) in
@[simp] lemma rid_symm_apply (x : E) : (rid 𝕜 E).symm x = x ⊗πₜ[𝕜] (1 : 𝕜) := by
  simp [rid]

end Unit

section Assoc

private def assocBack : E ⊗π[𝕜] (F ⊗π[𝕜] G) →L[𝕜] E ⊗π[𝕜] F ⊗π[𝕜] G :=
  lift ((mapL.flip (ContinuousLinearMap.id 𝕜 G)).comp (tmul 𝕜))

private def assocFwd : E ⊗π[𝕜] F ⊗π[𝕜] G →L[𝕜] E ⊗π[𝕜] (F ⊗π[𝕜] G) :=
  lift (((mapL (ContinuousLinearMap.id 𝕜 E)).comp (tmul 𝕜).flip).flip)

private lemma assocBack_tmul (x : E) (t : F ⊗π[𝕜] G) :
    assocBack (x ⊗πₜ[𝕜] t) = map (tmul 𝕜 x) (ContinuousLinearMap.id 𝕜 G) t := by
  simp [assocBack]

private lemma assocFwd_tmul (t : E ⊗π[𝕜] F) (z : G) :
    assocFwd (t ⊗πₜ[𝕜] z) = map (ContinuousLinearMap.id 𝕜 E) ((tmul 𝕜).flip z) t := by
  simp [assocFwd]

variable (𝕜 E F G) in
/-- Associator. -/
def assoc : E ⊗π[𝕜] F ⊗π[𝕜] G ≃ₗᵢ[𝕜] E ⊗π[𝕜] (F ⊗π[𝕜] G) := by
  refine isoOfInverses assocFwd assocBack ?_ ?_ ?_ ?_
  · refine opNorm_le _ zero_le_one fun t z => ?_
    rw [assocFwd_tmul, one_mul, mul_comm]
    apply le_of_opNorm_le
    refine (norm_map_le _ _).trans ?_
    calc
      _ ≤ 1 * (1 * ‖z‖) := mul_le_mul (norm_id_le) (le_of_opNorm_le _
        (by rw [opNorm_flip]; exact norm_tmul_le_one _ _ _) _) (norm_nonneg ((tmul 𝕜).flip z)) zero_le_one
      _ = _ := by simp
  · refine opNorm_le _ zero_le_one fun x t => ?_
    rw [assocBack_tmul, one_mul]
    apply le_of_opNorm_le
    refine (norm_map_le _ _).trans ?_
    calc
      _ ≤ (1 * ‖x‖) * 1 := mul_le_mul (le_of_opNorm_le _ (norm_tmul_le_one _ _ _) _)
        norm_id_le (norm_nonneg (ContinuousLinearMap.id 𝕜 G)) (mul_nonneg zero_le_one (norm_nonneg _))
      _ = _ := by simp
  · ext t z
    induction t with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | tmul => simp [assocFwd_tmul, assocBack_tmul]
    | add s t hs ht => rw [map_add, add_apply, map_add, map_add, hs, ht]
  · ext x t
    induction t with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | tmul => simp [assocFwd_tmul, assocBack_tmul]
    | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]

variable (𝕜)

@[simp]
lemma assoc_tmul (x : E) (y : F) (z : G) :
    assoc 𝕜 E F G (x ⊗πₜ[𝕜] y ⊗πₜ[𝕜] z) = x ⊗πₜ[𝕜] (y ⊗πₜ[𝕜] z) := by
  change assocFwd _ = _
  simp [assocFwd_tmul]

@[simp]
lemma assoc_symm_tmul (x : E) (y : F) (z : G) :
    (assoc 𝕜 E F G).symm (x ⊗πₜ[𝕜] (y ⊗πₜ[𝕜] z)) = x ⊗πₜ[𝕜] y ⊗πₜ[𝕜] z := by
  change assocBack _ = _
  simp [assocBack_tmul]

end Assoc

/-- Simultaneous change of factors. -/
def congr (f : E ≃L[𝕜] G) (g : F ≃L[𝕜] H) :
    E ⊗π[𝕜] F ≃L[𝕜] G ⊗π[𝕜] H :=
  .equivOfInverse' (map f.toContinuousLinearMap g.toContinuousLinearMap)
    (map f.symm.toContinuousLinearMap g.symm.toContinuousLinearMap)
    (by ext; simp) (by ext; simp)

lemma congr_apply (f : E ≃L[𝕜] G) (g : F ≃L[𝕜] H) (t : E ⊗π[𝕜] F) :
    congr f g t = map f.toContinuousLinearMap g.toContinuousLinearMap t := by rfl

@[simp]
lemma congr_tmul (f : E ≃L[𝕜] G) (g : F ≃L[𝕜] H) (x : E) (y : F) :
    congr f g (x ⊗πₜ[𝕜] y) = f x ⊗πₜ[𝕜] g y := by simp [congr_apply]

@[simp]
lemma symm_congr (f : E ≃L[𝕜] G) (g : F ≃L[𝕜] H) :
    (congr f g).symm = congr f.symm g.symm := by rfl

end OAI.NumberTheory.Langlands.PTensor

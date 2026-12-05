module

public import OAI.Yamabe.Manifolds.Alternating.Finite
public import Mathlib.Topology.Algebra.Module.Determinant

namespace OAI

/-!
# Alternating forms in top degree

Evaluation in a basis identifies top degree forms with their value space.
We also bundle the determinant as a form.
-/

@[expose] public section
noncomputable section

namespace Yamabe.Manifolds.Alternating
open Module

variable {n : ℕ} {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (b : Basis (Fin n) ℝ E)

lemma ext_basis {α β : Alternating E V n} (h : α b = β b) : α = β := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply Basis.ext_alternating b
  intro i hi
  let σ := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
  change α.toAlternatingMap (b ∘ σ) = β.toAlternatingMap (b ∘ σ)
  rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
  exact congrArg (_ • ·) h

/-- Determinant in a basis. -/
def basisDet : Alternating E ℝ n :=
  letI := Module.Finite.of_basis b
  equivAlg.symm b.det

lemma basisDet_apply (v : Fin n → E) : basisDet b v = b.det v := rfl

lemma basisDet_self : basisDet b b = 1 :=
  b.det_self

/-- Evaluating a top degree form via its evaluation in a basis. -/
lemma apply_det (α : Alternating E V n) (v : Fin n → E) :
    α v = b.det v • α b := by
  have h : α = (basisDet b).smulRight (α b) :=
    ext_basis b (by rw [ContinuousAlternatingMap.smulRight_apply, basisDet_self, one_smul])
  exact DFunLike.congr_fun h v

lemma pull_end [FiniteDimensional ℝ E] (h : finrank ℝ E = n)
    (A : E →L[ℝ] E) (α : Alternating E V n) :
    pull A α = A.det • α := by
  let b := finBasisOfFinrankEq ℝ E h
  apply ext_basis b
  change α (A.toLinearMap ∘ b) = A.det • α b
  rw [apply_det b α, Basis.det_comp, Basis.det_self, mul_one]

lemma apply_end [FiniteDimensional ℝ E] (h : finrank ℝ E = n)
    (A : E →L[ℝ] E) (α : Alternating E V n) (v : Fin n → E) :
    α (A ∘ v) = A.det • α v :=
  DFunLike.congr_fun (pull_end h A α) v

/-- Evaluation in a basis. -/
def evalBasis : Alternating E V n ≃L[ℝ] V where
  toFun α := α b
  invFun := (basisDet b).smulRight
  right_inv x := by
    change (basisDet b b) • x = x
    rw [basisDet_self, one_smul]
  left_inv _ := ext_basis b (by
    rw [ContinuousAlternatingMap.smulRight_apply, basisDet_self, one_smul])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_eval_const _
  continuous_invFun :=
    (((Alternating.mapL (E := E) (U := ℝ) (V := V) (n := n)).flip (basisDet b)).comp
      (ContinuousLinearMap.lsmul ℝ ℝ (E := V)).flip).continuous

lemma evalBasis_apply (α : Alternating E V n) : evalBasis b α = α b := rfl

lemma evalBasis_symm_apply (x : V) (v : Fin n → E) :
    (evalBasis b).symm x v = b.det v • x := rfl

end Yamabe.Manifolds.Alternating

end

end

end OAI

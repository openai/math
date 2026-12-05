module

import Mathlib.Analysis.InnerProductSpace.Adjoint
public import OAI.Yamabe.Rn.Coordinates

namespace OAI

/-! SO(4) and its topology. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Topology

namespace Yamabe.Monopole

local notation "O" => E4 ≃ₗᵢ[ℝ] E4

namespace SO4

def determinant : (O) →* ℝ where
  toFun f := f.toLinearMap.det
  map_one' := LinearMap.det_id
  map_mul' f g := LinearMap.det_comp f.toLinearMap g.toLinearMap

lemma abs_determinant (f : O) : |determinant f| = 1 := by
  let b := E4.basis
  have h : (⇑(b.map f)) = ⇑f.toLinearMap ∘ ⇑b.toBasis := by ext; simp
  have := b.det_to_matrix_orthonormalBasis (b.map f)
  rw [h, b.toBasis.det_comp, b.toBasis.det_self, mul_one] at this
  exact this

lemma determinant_of_pos (f : O) (h : 0 < f.toLinearMap.det) : determinant f = 1 :=
  (abs_of_pos h).symm.trans (abs_determinant f)

end SO4

/-- The special orthogonal group. -/
def SO4 : Type := SO4.determinant.ker
deriving Group

namespace SO4

def mk (f : O) (h : 0 < f.toLinearMap.det) : SO4 := ⟨f, determinant_of_pos f h⟩

def val : SO4 →* (O) := determinant.ker.subtype

lemma val_injective : Function.Injective val := Subtype.val_injective

@[simp] lemma val_mk (f : O) (h : 0 < f.toLinearMap.det) : val (mk f h) = f := rfl

lemma det (R : SO4) : (val R).toLinearMap.det = 1 := R.2
lemma det_pos (R : SO4) : 0 < (val R).toLinearMap.det := by rw [det]; exact one_pos

@[ext] lemma ext {R S : SO4} (h : val R = val S) : R = S := val_injective h

def mat : SO4 →* (E4 →L[ℝ] E4) where
  toFun R := (val R).toContinuousLinearEquiv.toContinuousLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma mat_apply (R : SO4) (x : E4) : mat R x = val R x := rfl

lemma mat_injective : Function.Injective mat := by
  intro R S h
  apply ext
  apply LinearIsometryEquiv.ext; intro x
  simpa using DFunLike.congr_fun h x

instance : MetricSpace SO4 := MetricSpace.induced _ mat_injective inferInstance

lemma isometry_mat : Isometry mat := fun _ _ => rfl

@[fun_prop] lemma continuous_mat : Continuous mat := isometry_mat.continuous

lemma isEmbedding_mat : IsEmbedding mat := isometry_mat.isEmbedding

instance : IsTopologicalGroup SO4 where
  continuous_mul := by
    apply isEmbedding_mat.continuous_iff.mpr
    simp only [Function.comp_def, map_mul]
    fun_prop
  continuous_inv := by
    apply isEmbedding_mat.continuous_iff.mpr
    refine (ContinuousLinearMap.adjoint.continuous.comp continuous_mat).congr ?_
    exact fun R => (val R).adjoint_eq_symm

instance : MeasurableSpace SO4 := borel _
instance : BorelSpace SO4 := ⟨rfl⟩

end SO4
end Yamabe.Monopole

end

end OAI

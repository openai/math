module

public import Mathlib.Analysis.Matrix.Normed
public import OAI.LinearAlgebra.Langlands.Vector

/-!
# Ultrametric matrix lemmas
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Costume

variable {I : Type} [Fintype I]

section Norm

variable {J K : Type} [Fintype J] [Fintype K]
variable {R : Type} [SeminormedRing R]

lemma norm_entry (A : Matrix I J R) (i j) : ‖A i j‖ ≤ ‖A‖ :=
  Matrix.norm_entry_le_entrywise_sup_norm A

lemma norm_id [NormOneClass R] [DecidableEq I] : ‖(1:Matrix I I R)‖ ≤ 1 := by
  refine (Matrix.norm_le_iff zero_le_one).mpr fun i j => ?_
  rw [one_apply]
  split <;> simp

variable [u : IsUltrametricDist R]
include u

lemma matrix_ultra : IsUltrametricDist (Matrix I J R) :=
  ⟨fun x y z =>
    by
      rw [dist_eq_norm]
      refine (Matrix.norm_le_iff (by positivity)).mpr fun i j => ?_
      rw [Matrix.sub_apply, ←dist_eq_norm]
      exact (IsUltrametricDist.dist_triangle_max (x i j) (y i j) (z i j)).trans (max_le_max
        (by rw [dist_eq_norm, dist_eq_norm]; exact norm_entry (x - y) i j)
        (by rw [dist_eq_norm, dist_eq_norm]; exact norm_entry (y - z) i j))⟩

lemma norm_mm (A : Matrix I J R) (B : Matrix J K R) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  refine (Matrix.norm_le_iff (by positivity)).mpr fun i j => ?_
  rw [mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ =>
    (norm_mul_le ..).trans (mul_le_mul (norm_entry ..) (norm_entry ..) (norm_nonneg _) (norm_nonneg _))

lemma norm_mv (A : Matrix I J R) (x : J → R) : ‖A *ᵥ x‖ ≤ ‖A‖ * ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun _ =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ =>
      (norm_mul_le ..).trans (mul_le_mul (norm_entry ..) (norm_le_pi_norm ..) (norm_nonneg _) (norm_nonneg _))

lemma norm_vm (x : I → R) (A : Matrix I J R) : ‖x ᵥ* A‖ ≤ ‖x‖ * ‖A‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun _ =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun _ _ =>
      (norm_mul_le ..).trans (mul_le_mul (norm_le_pi_norm ..) (norm_entry ..) (norm_nonneg _) (norm_nonneg _))

end Norm

variable [DecidableEq I]

/-- A square change of frame. -/
abbrev Change (I : Type) [Fintype I] [DecidableEq I] (R : Type) [Semiring R] :=
  (Matrix I I R)ˣ

def action {R : Type} [CommSemiring R] (A : Change I R) :
    (I → R) ≃ₗ[R] (I → R) where
  __ := A.val.mulVecLin
  invFun := A⁻¹.val.mulVec
  left_inv x := show A⁻¹.val *ᵥ A.val *ᵥ x = x by rw [mulVec_mulVec, A.inv_mul, one_mulVec]
  right_inv x := show A.val *ᵥ A⁻¹.val *ᵥ x = x by rw [mulVec_mulVec, A.mul_inv, one_mulVec]

/-- Integral and integral inverse. -/
structure Safe {R : Type} [SeminormedRing R] (A : Change I R) : Prop where
  front : ‖A.val‖ ≤ 1
  rear : ‖A⁻¹.val‖ ≤ 1

namespace Safe

variable {R : Type} [SeminormedRing R]
variable {A B : Change I R}

lemma inv (h : Safe A) : Safe A⁻¹ := ⟨h.rear, h.front⟩

lemma one [NormOneClass R] : Safe (1 : Change I R) := ⟨norm_id, norm_id⟩

variable [IsUltrametricDist R]

lemma mul (h : Safe A) (k : Safe B) : Safe (A * B) :=
  ⟨(norm_mm ..).trans ((mul_le_of_le_one_left (norm_nonneg _) h.front).trans k.front),
   (norm_mm ..).trans ((mul_le_of_le_one_left (norm_nonneg _) k.rear).trans h.rear)⟩

lemma mv_le (h : Safe A) (x : I → R) : ‖A.val *ᵥ x‖ ≤ ‖x‖ :=
  (norm_mv ..).trans (mul_le_of_le_one_left (norm_nonneg _) h.front)

lemma vm_le (h : Safe A) (x : I → R) : ‖x ᵥ* A.val‖ ≤ ‖x‖ :=
  (norm_vm ..).trans (mul_le_of_le_one_right (norm_nonneg _) h.front)

lemma mv (h : Safe A) (x : I → R) : ‖A.val *ᵥ x‖ = ‖x‖ :=
  (h.mv_le x).antisymm (by
    simpa only [mulVec_mulVec, A.inv_mul, one_mulVec] using h.inv.mv_le (A.val *ᵥ x))

lemma vm (h : Safe A) (x : I → R) : ‖x ᵥ* A.val‖ = ‖x‖ :=
  (h.vm_le x).antisymm (by
    simpa only [vecMul_vecMul, A.mul_inv, vecMul_one] using h.inv.vm_le (x ᵥ* A.val))

end Safe

lemma Safe.iso {R : Type} [SeminormedCommRing R] [IsUltrametricDist R]
    {A : Change I R} (h : Safe A) : Isometry (action A) :=
  Isometry.of_dist_eq fun x y => by rw [dist_eq_norm, dist_eq_norm, ←map_sub]; exact h.mv _

/-- Transpose. -/
def tr {R : Type} [CommSemiring R] (A : Change I R) : Change I R where
  val := A.valᵀ
  inv := A⁻¹.valᵀ
  val_inv := by rw [←transpose_mul, A.inv_mul, transpose_one]
  inv_val := by rw [←transpose_mul, A.mul_inv, transpose_one]

lemma Safe.tr {R : Type} [SeminormedCommRing R] {A : Change I R}
    (h : Safe A) : Safe (tr A) :=
  ⟨(norm_transpose _).trans_le h.front, (norm_transpose _).trans_le h.rear⟩

variable {W : Type}

/-- Block diagonal for color `w`. -/
structure Block {R : Type} [Semiring R] (w : I → W) (A : Change I R) : Prop where
  front : ∀ i j, w i ≠ w j → A.val i j = 0
  rear : ∀ i j, w i ≠ w j → A⁻¹.val i j = 0

namespace Block

variable {R : Type} [Semiring R] {w : I → W} {A B : Change I R}

lemma one : Block w (1 : Change I R) := by
  have h i j (ne : w i ≠ w j) : (1 : Matrix I I R) i j = 0 :=
    one_apply_ne (ne.imp (congrArg w))
  exact ⟨h, h⟩

lemma inv (h : Block w A) : Block w A⁻¹ := ⟨h.rear, h.front⟩

lemma mul_f (h : Block w A) (k : Block w B) (i j) (ne : w i ≠ w j) :
    (A.val * B.val) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun u _ => ?_
  rcases eq_or_ne (w i) (w u) with e | e
  · rw [k.front _ _ (e ▸ ne), mul_zero]
  · rw [h.front _ _ e, zero_mul]

lemma mul (h : Block w A) (k : Block w B) : Block w (A * B) :=
  ⟨h.mul_f k, k.inv.mul_f h.inv⟩

end Block

lemma Block.tr {R : Type} [CommSemiring R] {w : I → W} {A : Change I R}
    (h : Block w A) : Block w (tr A) :=
  ⟨fun _ _ ne => h.front _ _ ne.symm, fun _ _ ne => h.rear _ _ ne.symm⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Costume

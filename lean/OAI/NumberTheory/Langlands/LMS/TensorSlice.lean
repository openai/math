module

public import OAI.NumberTheory.Langlands.LMS.Centered
public import OAI.NumberTheory.Langlands.BTMetric.Projection
import OAI.NumberTheory.Langlands.CAT0Projection

/-!
# Tensor range and cylinders

If right factors are centered, the tail of a displacement on the tensor
dominates the tail on the left factors. Indeed, dropping the centered
part realizes metric projection onto a cylinder.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS

open Langlands

open Set

variable {C : Ac} [Tensor C] [Rows C] (S : LMS C) {A B : Row C}

theorem geoConvex_range_mul (A B : Row C) :
    GeoConvex (range (fun p : S A × S B => S.mul p.1 p.2)) := by
  rintro _ ⟨⟨x, y⟩, rfl⟩ _ ⟨⟨z, w⟩, rfl⟩ t - -
  exact ⟨(_, _), S.mul_interp x z y w t⟩

theorem isClosed_mul_centered (A B : Row C) :
    IsClosed ((fun p : S A × S B => S.mul p.1 p.2) '' {p | S.Centered p.1}) := by
  let s := {p : S A × S B | S.Centered p.1}
  have hs : IsClosed s := (S.isClosed_centered A).preimage continuous_fst
  have : CompleteSpace s := hs.completeSpace_coe
  rw [← range_domRestrict]
  refine AntilipschitzWith.isClosed_range (K := 1) ?_
    ((S.lipschitz_mul A B).uniformContinuous.comp uniformContinuous_subtype_val)
  apply AntilipschitzWith.of_le_mul_dist
  rintro ⟨⟨x, y⟩, hx⟩ ⟨⟨z, w⟩, hz⟩
  rw [NNReal.coe_one, one_mul]
  change S.Centered x at hx
  change max (dist x z) (dist y w) ≤ dist (S.mul x y) (S.mul z w)
  rw [max_le_iff]
  constructor <;> apply le_of_sq_le_sq _ dist_nonneg <;> rw [hx.dist_mul_sq_left hz]
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

theorem isClosed_range_mul [S.Pure] (A B : Row C) :
    IsClosed (range (fun p : S A × S B => S.mul p.1 p.2)) := by
  convert S.isClosed_mul_centered A B using 1
  refine Subset.antisymm ?_ (image_subset_range ..)
  rintro _ ⟨⟨x, y⟩, rfl⟩
  refine ⟨(shift x (-rk x), shift y (rk x)), S.centered_shift x, ?_⟩
  dsimp only
  rw [S.shift_mul_shift, neg_add_cancel, shift_zero]

theorem isSlice_mul_left (A : Row C) (y : S B) :
    BTMetric.IsSlice (range fun x : S A => S.mul x y) where
  nonempty := ⟨_, 0, rfl⟩
  complete := (S.isometry_mul_left A y).isClosedEmbedding.isClosed_range.isComplete
  convex := by
    rintro _ ⟨x, rfl⟩ _ ⟨z, rfl⟩ t - -
    exact ⟨_, (S.isometry_mul_left A y).interp x z t⟩
  sup := by rintro _ _ ⟨x, rfl⟩ ⟨z, rfl⟩; exact ⟨_, S.mul_sup_left x z y⟩
  inf := by rintro _ _ ⟨x, rfl⟩ ⟨z, rfl⟩; exact ⟨_, S.mul_inf_left x z y⟩
  shift_mem := by rintro _ ⟨x, rfl⟩ t; exact ⟨_, S.shift_mul x y t⟩

@[simp] theorem tail₂_mul_left (x x' : S A) (y : S B) (t : ℝ) :
    tail₂ (S.mul x y) (S.mul x' y) t = tail₂ x x' t := by
  simp [tail₂, ← S.shift_mul]

theorem geoProj_mul (x : S A) {y : S B} (hy : S.Centered y) :
    geoProj (range fun z : S A => S.mul z (0 : S B)) (S.mul x y) = S.mul x 0 := by
  symm
  apply IsGeoProj.eq
  refine ⟨⟨x, rfl⟩, ?_⟩
  rintro _ ⟨z, rfl⟩
  rw [S.dist_mul_right, S.dist_mul_left, hy.dist_mul_sq_right (S.centered_zero B)]
  exact le_of_eq (add_comm ..)

theorem tail₂_le_tail₂_mul (x x' : S A) {y y' : S B} (hy : S.Centered y) (hy' : S.Centered y')
    (t : ℝ) : tail₂ x x' t ≤ tail₂ (S.mul x y) (S.mul x' y') t := by
  have h := (S.isSlice_mul_left A (0 : S B)).tail₂_le (S.mul x y) (S.mul x' y') t
  rwa [S.geoProj_mul _ hy, S.geoProj_mul _ hy', S.tail₂_mul_left] at h

end OAI.NumberTheory.Langlands.LMS

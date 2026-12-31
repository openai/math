module

public import OAI.NumberTheory.Langlands.Tensor.Perimeter.Faces
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Faces in a plane are segments
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Perimeter

open Filter
open scoped Topology

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {s : Finset E} {u n v x y : E}
variable [Fact (Module.finrank ℝ E = 2)]

/-- Exposed faces for nonzero normals are segments between two generating points. -/
theorem face_segment (hs : s.Nonempty) (hn : n ≠ 0) :
    ∃ x ∈ face s n, ∃ y ∈ face s n,
      convexHull ℝ (face s n : Set E) = segment ℝ x y := by
  obtain ⟨⟨x,y⟩,hxy,h⟩ := Finset.exists_max_image _ (fun p => dist p.1 p.2)
    ((face_nonempty hs n).product (face_nonempty hs n))
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
  refine ⟨x,hx,y,hy, Set.Subset.antisymm (convexHull_min ?_ (convex_segment ..))
    ((convex_convexHull ..).segment_subset
      (subset_convexHull ℝ _ hx) (subset_convexHull ℝ _ hy))⟩
  intro z hz
  have dx : dist z x ≤ dist y x :=
    dist_comm x y ▸ h (z,x) (Finset.mem_product.mpr ⟨hz,hx⟩)
  have dy : dist y z ≤ dist y x :=
    dist_comm x y ▸ h (y,z) (Finset.mem_product.mpr ⟨hy,hz⟩)
  rcases eq_or_ne y x with rfl|hyx
  · simp_all
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp
    (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero hn (sub_ne_zero.mpr hyx)
      (face_sub hz hx) (face_sub hy hx))
  rw [segment_eq_image']
  refine ⟨t, ?_, by simp [ht]⟩
  have bound (a : ℝ) (ha : ‖a • (y-x)‖ ≤ dist y x) : a ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm] at ha
    exact (le_abs_self _).trans
      ((mul_le_mul_iff_of_pos_right (dist_pos.mpr hyx)).mp (by rwa [one_mul]))
  refine ⟨sub_le_self_iff _ |>.mp (bound (1-t) ?_), bound t ?_⟩
  · rwa [sub_smul, one_smul, ht, sub_sub_sub_cancel_right, ← dist_eq_norm]
  · rwa [ht, ← dist_eq_norm]

omit [Fact (Module.finrank ℝ E = 2)] in
lemma suppFun_eq_of_hull {s' : Finset E} (hs : s.Nonempty) (hs' : s'.Nonempty)
    (h : convexHull ℝ (s : Set E) = convexHull ℝ (s' : Set E)) :
    suppFun s = suppFun s' := by
  funext n
  exact (suppFun_le hs fun _ hx =>
    hull_le_suppFun (h ▸ subset_convexHull ℝ (s : Set E) hx) _).antisymm
    (suppFun_le hs' fun _ hx =>
      hull_le_suppFun (h.symm ▸ subset_convexHull ℝ (s' : Set E) hx) _)

lemma face_center (hs : s.Nonempty) (hn : n ≠ 0) :
    ∃ v, ∀ u, suppFun (face s n) u - suppFun (face s n) (-u) = ⟪u,v⟫ := by
  classical
  obtain ⟨x,-,y,-,h⟩ := face_segment hs hn
  refine ⟨x+y, fun u => ?_⟩
  rw [suppFun_eq_of_hull (face_nonempty hs n) (Finset.insert_nonempty x {y}) (by
        simpa [convexHull_pair] using h),
    suppFun_pair, suppFun_pair, inner_add_right, inner_neg_left, inner_neg_left]
  grind

end OAI.NumberTheory.Langlands.Tensor.Perimeter

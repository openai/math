module

public import OAI.NumberTheory.Langlands.Tensor.Support
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Convex.Exposed

/-!
# Polygon perimeter by exposed edges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Perimeter

open Filter
open scoped Topology

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {s : Finset E} {u n v x y : E}

/-- Points maximal for the inner product with n. -/
def exposed (K : Set E) (n : E) : Set E :=
  {x ∈ K | ∀ y ∈ K, ⟪n, y⟫ ≤ ⟪n, x⟫}

/-- Outward unit normals of edges. -/
def edgeNormals (K : Set E) : Set E :=
  {n | ‖n‖ = 1 ∧ (exposed K n).Nontrivial}

/-- Polygon perimeter (for K the convex hull of a finite set in a plane).
Sum of lengths of exposed edges over outward unit normals. Thus both sides
count in case of a segment. -/
def polygonPerimeter (K : Set E) : ℝ :=
  ∑ᶠ n ∈ edgeNormals K, Metric.diam (exposed K n)

def face (s : Finset E) (n : E) : Finset E :=
  s.filter fun x => ⟪n, x⟫ = suppFun s n

lemma mem_face : x ∈ face s n ↔ x ∈ s ∧ ⟪n, x⟫ = suppFun s n :=
  Finset.mem_filter

lemma face_nonempty (hs : s.Nonempty) (n : E) : (face s n).Nonempty := by
  obtain ⟨x, hx, h⟩ := suppFun_attain hs n
  exact ⟨_, mem_face.mpr ⟨hx, h.symm⟩⟩

lemma hull_le_suppFun (hx : x ∈ convexHull ℝ (s : Set E)) (n : E) :
    ⟪n, x⟫ ≤ suppFun s n :=
  convexHull_min (fun _ hy => le_suppFun hy n)
    (convex_halfSpace_le (innerSL ℝ n).toLinearMap.isLinear _) hx

lemma exposed_hull (s : Finset E) (n : E) :
    exposed (convexHull ℝ (s : Set E)) n = convexHull ℝ (face s n : Set E) := by
  let K := convexHull ℝ (s : Set E)
  let L := convexHull ℝ (face s n : Set E)
  let F := exposed K n
  have e : IsExposed ℝ K F := fun _ => ⟨innerSL ℝ n, rfl⟩
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (e.convex (convex_convexHull ..)))
  · have h : K ⊆ {x ∈ K | x ∈ F → x ∈ L} := by
      refine convexHull_min ?_ (convex_iff_openSegment_subset.mpr ?_)
      · intro x hx
        refine ⟨subset_convexHull ℝ _ hx, fun hx' =>
          subset_convexHull ℝ _ (mem_face.mpr ⟨hx, (le_suppFun hx n).antisymm
            (suppFun_le ⟨x,hx⟩ ?_)⟩)⟩
        exact fun y hy => hx'.2 y (subset_convexHull ℝ _ hy)
      · rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ z hz
        refine ⟨(convex_convexHull ..).openSegment_subset hx hy hz, fun hz' =>
          (convex_convexHull ..).openSegment_subset
            (hx' (e.isExtreme.left_mem_of_mem_openSegment hx hy hz' hz))
            (hy' (e.isExtreme.right_mem_of_mem_openSegment hx hy hz' hz)) hz⟩
    exact fun _ hx => (h hx.1).2 hx
  · intro x hx
    obtain ⟨hx,e'⟩ := mem_face.mp hx
    exact ⟨subset_convexHull ℝ _ hx, fun _ hy => e'.symm ▸ hull_le_suppFun hy n⟩

lemma edgeNormal_iff : n ∈ edgeNormals (convexHull ℝ (s : Set E)) ↔
    ‖n‖ = 1 ∧ (face s n : Set E).Nontrivial := by
  simp only [edgeNormals, exposed_hull, Set.mem_ofPred_eq]
  apply and_congr_right
  intro _
  refine ⟨?_, fun h => h.mono (subset_convexHull ..)⟩
  contrapose!
  intro h
  rwa [h.convex.convexHull_eq]

lemma face_sub (hx : x ∈ face s n) (hy : y ∈ face s n) : ⟪n, x - y⟫ = 0 := by
  rw [inner_sub_right, (mem_face.mp hx).2, (mem_face.mp hy).2, sub_self]

omit [InnerProductSpace ℝ E] in
lemma ne_zero (hn : ‖n‖ = 1) : n ≠ 0 := by
  exact norm_ne_zero_iff.mp (by simp [hn])

variable [Fact (Module.finrank ℝ E = 2)]

lemma unit_par (hv : v ≠ 0) (hu : ‖u‖ = 1) (hn : ‖n‖ = 1)
    (h : ⟪u,v⟫ = 0) (h' : ⟪n,v⟫ = 0) : n = u ∨ n = -u := by
  rw [real_inner_comm] at h h'
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp
    (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero hv (ne_zero hu) h' h)
  rw [norm_smul, hu, mul_one, Real.norm_eq_abs] at hn
  rcases abs_eq (by norm_num) |>.mp hn with rfl|rfl <;> simp

lemma finite_edgeNormals (s : Finset E) :
    (edgeNormals (convexHull ℝ (s : Set E))).Finite := by
  let N (v : E) := {n | v ≠ 0 ∧ ‖n‖ = 1 ∧ ⟪n,v⟫ = 0}
  have fin v : (N v).Finite := by
    rcases (N v).eq_empty_or_nonempty with r | ⟨u,hv,hu,h⟩
    · simp [r]
    refine (Set.finite_singleton (-u) |>.insert u).subset fun n hn => ?_
    exact unit_par hv hu hn.2.1 h hn.2.2
  refine (s.finite_toSet.biUnion fun x _ =>
    s.finite_toSet.biUnion fun y _ => fin (x-y)).subset fun n hn => ?_
  obtain ⟨hn,x,hx,y,hy,hxy⟩ := edgeNormal_iff.mp hn
  exact Set.mem_biUnion (mem_face.mp hx).1 (Set.mem_biUnion (mem_face.mp hy).1
    ⟨sub_ne_zero.mpr hxy, hn, face_sub hx hy⟩)

def edges (s : Finset E) : Finset E := (finite_edgeNormals s).toFinset

lemma mem_edges : n ∈ edges s ↔ ‖n‖ = 1 ∧ (face s n : Set E).Nontrivial := by
  simp [edges, edgeNormal_iff]

end OAI.NumberTheory.Langlands.Tensor.Perimeter

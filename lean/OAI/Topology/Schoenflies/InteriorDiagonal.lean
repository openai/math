import Mathlib.Tactic
import OAI.Topology.Schoenflies.BarycentricCoordinates

/-!
A parity function that jumps across each edge detects an interior diagonal of a simple polygon in
general position.
-/

namespace OAI.Topology.Schoenflies.EarDecomposition

open Set Function Filter _root_.Topology
open scoped BigOperators
noncomputable section

abbrev VertexSequence := ℤ→ℂ

abbrev edge (F : VertexSequence) (i : ℤ) := segment ℝ (F i) (F (i+1))

abbrev openEdge (F : VertexSequence) (i : ℤ) := openSegment ℝ (F i) (F (i+1))

structure IsGenericPolygon (F : VertexSequence) (n : ℤ) : Prop where
  three_le : 3 ≤ n
  periodic : Periodic F n
  distinct_vertices (i j : ℤ)(a : i < j)(b : j < i + n) : F i ≠ F j
  noncollinear : ∀ i j k : ℤ, i < j→j < k→ k < i + n→ cross (F j-F i) (F k-F i) ≠ 0

  disjoint_openEdges : ∀ i j : ℤ, i < j→j < i + n → Disjoint (openEdge F i) (openEdge F j)

def trace (F : VertexSequence) : Set ℂ := ⋃i, edge F i

def IsSubpolygon (F G : VertexSequence) (a b : ℤ) : Prop :=
  Periodic G (b-a+1) ∧ ∀ ⦃i⦄ (_h : a ≤ i)(_e : i ≤ b), G i = F i

abbrev Parity := ZMod 2

structure IsWindingParity (shade : (n : ℤ)→VertexSequence→ℂ→Parity) : Prop where

  locally_constant : ∀ ⦃n F x⦄, IsGenericPolygon F n→ x ∉ trace F →shade n F =ᶠ[𝓝 x] fun _ => shade n F x

  edge_jump (n F) : IsGenericPolygon F n → ∃ p : Parity, ∀i : ℤ, ∀ x ∈ openEdge F i,
    ∀ᶠ y in 𝓝 x, (0 < cross (F (i+1)-F i) (y-F i)→ shade n F y = p) ∧
      (cross (F (i+1)-F i) (y-F i) < 0→ shade n F y = p+1)

  zero_of_separated : ∀⦃n F x⦄, IsGenericPolygon F n→ (∃ l : ℂ→L[ℝ]ℝ, ∀ i : ℤ, l (F i) < l x)→ shade n F x = 0
  split : ∀⦃n F a b P Q x⦄ (_e : a+1 < b) (_l : b+1 < a + n), IsGenericPolygon F n → IsGenericPolygon P (b-a+1) → IsGenericPolygon Q (a+n-b+1) → IsSubpolygon F P a b → IsSubpolygon F Q b (a+n) → x ∉ trace F → x ∉ trace P → x ∉ trace Q → shade n F x = shade (b-a+1) P x+shade (a+n-b+1) Q x

def DiagonalIn (F : VertexSequence) (i j : ℤ) (T : Set ℂ) : Prop := openSegment ℝ (F i) (F j) ⊆ T

def IsInteriorDiagonal (φ:ℂ→ Parity)(F:VertexSequence)(i j:ℤ):Prop := DiagonalIn F i j {x| x∉trace F∧ φ x=1}

def HasWindingParity : Prop := ∃ shade, IsWindingParity shade

def HasInteriorDiagonals : Prop :=
  ∀ shade, IsWindingParity shade→ ∀ ⦃F n⦄, IsGenericPolygon F n → 4 ≤ n→ ∃ i j : ℤ, i+1 < j ∧ j+1 <
    i + n ∧ IsInteriorDiagonal (shade n F) F i j

end

end OAI.Topology.Schoenflies.EarDecomposition

namespace OAI.Topology.Schoenflies.EarDecomposition

open Set Function Filter _root_.Topology
noncomputable section

variable {n i j a b : ℤ} {F : VertexSequence}

lemma edge_periodic {G} (F : IsGenericPolygon G n) : Periodic (edge G) n :=
  fun x => by simp only [edge, F.periodic x, show x+n+1 = x+1+n from by omega, F.periodic (x+1)]

lemma openEdge_periodic {G} (F : IsGenericPolygon G n) : Periodic (openEdge G) n :=
  fun x => by simp only [openEdge, F.periodic x, show x+n+1 = x+1+n from by omega, F.periodic (x+1)]

lemma vertex_mem_trace (i : ℤ) : F i ∈ trace F := mem_iUnion.mpr ⟨i, left_mem_segment ..⟩

lemma edge_subset_trace (i : ℤ) : edge F i ⊆ trace F := subset_iUnion ..

lemma openEdge_subset_trace (i : ℤ) : openEdge F i ⊆ trace F :=
  (openSegment_subset_segment ..).trans (edge_subset_trace i)

namespace IsGenericPolygon

lemma length_pos (f : IsGenericPolygon F n) : 0 < n := by linarith[f.three_le]

lemma exists_shift (f : IsGenericPolygon F n) (i j : ℤ) : ∃ k : ℤ, j+k • n ∈ Ico i (i+n) :=
  (existsUnique_add_zsmul_mem_Ico f.length_pos j i).exists

lemma trace_eq_iUnion (f : IsGenericPolygon F n) (a) : trace F = ⋃ i ∈ Ico a (a+n), edge F i := by
  refine le_antisymm (iUnion_subset fun i => ?_) (iUnion₂_subset fun j _ => edge_subset_trace j)
  obtain ⟨k, u⟩ := f.exists_shift a i
  exact fun x v => mem_iUnion₂.mpr ⟨_, u, (edge_periodic f |>.zsmul k i).symm ▸ v⟩

lemma isCompact_trace (f : IsGenericPolygon F n) : IsCompact (trace F) := by
  rw [f.trace_eq_iUnion 0]; exact (finite_Ico ..).isCompact_biUnion fun i _ => (show IsCompact _ from by rw [edge, segment_eq_image_lineMap]; exact isCompact_Icc.image (by rw [show (AffineMap.lineMap (F i) (F (i+1)) : ℝ→ℂ) = (fun t => (1-t)• F i+t • F (i+1)) from funext fun t => AffineMap.lineMap_apply_module ..]; fun_prop))

lemma adjacent_ne (f : IsGenericPolygon F n) (i : ℤ) : F i ≠ F (i+1) :=
  f.distinct_vertices _ _ (by omega) (by linarith [f.three_le])

lemma disjoint_edges (f : IsGenericPolygon F n) {i j : ℤ} (h : F i ≠ F j) :
    Disjoint (openEdge F i) (openEdge F j) := by
  obtain ⟨k, u, v⟩ := f.exists_shift i j
  rw [← openEdge_periodic f |>.zsmul k j]
  refine f.disjoint_openEdges _ _ (lt_of_le_of_ne u ?_) v
  rintro e; exact h (e ▸ f.periodic.zsmul k j)

lemma cross_swap_base {x y z : ℂ} : cross (x-y) (z-y) = -cross (y-x) (z-x) := by simp [cross]; ring

lemma cross_swap_vectors {x y z : ℂ} : cross (x-y) (z-y) = -cross (z-y) (x-y) := by
  simp [cross]; ring

lemma noncollinear_of_distinct (f : IsGenericPolygon F n) {i j k : ℤ} (a : F i ≠ F j)
    (b : F i ≠ F k) (c : F j ≠ F k) :
    cross (F j-F i) (F k-F i) ≠ 0 := by
  obtain ⟨r, u, v⟩ := f.exists_shift i j
  obtain ⟨s, p, q⟩ := f.exists_shift i k
  have B : j+r • n ≠ i := fun h => a (h ▸ f.periodic.zsmul r j)
  have C : k+s • n ≠ i := fun h => b (h ▸ f.periodic.zsmul s k)
  have D : j+r • n ≠ k+s • n :=
    fun h => c ((f.periodic.zsmul r j).symm.trans (by rw [h, f.periodic.zsmul s k]))
  rw [←f.periodic.zsmul r j, ←f.periodic.zsmul s k]
  rcases lt_or_gt_of_ne D with l|l
  · exact f.noncollinear i _ _ (u.lt_of_ne B.symm) l q
  rw [cross_swap_vectors]; exact neg_ne_zero.mpr (f.noncollinear i _ _ (p.lt_of_ne C.symm) l v)

lemma vertex_notMem_openEdge (f : IsGenericPolygon F n) (i j : ℤ) : F i ∉ openEdge F j := by
  intro m; have k := f.adjacent_ne j
  have a : F i≠ F j:= by rintro e;rw [e] at m; exact k (left_mem_openSegment_iff.mp m)
  have b : F i≠ F (j+1):= by rintro e;rw [e] at m; exact k (right_mem_openSegment_iff.mp m)
  apply f.noncollinear_of_distinct k a.symm b.symm
  rw [openEdge, openSegment_eq_image_lineMap ℝ (F j) (F (j+1))] at m
  obtain ⟨t, u, e⟩ := m
  rw [← e];simp [AffineMap.lineMap_apply_module, cross]; ring

lemma notMem_other_edge {x} (f : IsGenericPolygon F n) (h : x ∈ openEdge F i) (g : F i ≠ F j) :
    x ∉ edge F j := by
  intro u; rw [edge, ← insert_endpoints_openSegment] at u
  rcases u with k|k
  · exact f.vertex_notMem_openEdge _ _ (k ▸ h)
  rcases k with l|l
  · exact f.vertex_notMem_openEdge _ _ (l ▸ h)
  exact disjoint_left.mp (f.disjoint_edges g) h l

end IsGenericPolygon

end

end OAI.Topology.Schoenflies.EarDecomposition

namespace OAI.Topology.Schoenflies.EarDecomposition

open Set Function Filter _root_.Topology Metric Module Complex
open scoped ContDiff NNReal _root_.Topology Function Complex Real
noncomputable section

open BarycentricCoordinates
section Bary
variable {A B C y : ℂ} (u : cross (A-B) (C-B) ≠ 0)

include u in
private lemma triangle_bounds (h : y ∈ convexHull ℝ ({B, A, C} : Set ℂ)) :
    0 ≤ left A B C y ∧ 0 ≤ right A B C y ∧ height A B C y ≤ 1 := by
 apply (convexHull_min (t:={y|0≤left A B C y ∧ 0≤right A B C y ∧ height A B C y ≤ 1}) ?_ ?_ h)
 · intro x hx
   rcases (show x=B∨x=A∨x=C from hx) with rfl|rfl|rfl
   all_goals change 0 ≤ _ ∧ 0 ≤ _ ∧ _ ≤ _; simp [height, right, left_first u, left_first (cross_ne_zero_swap u)]
 intro x s y t i j p q f
 obtain ⟨s1, s2, s3⟩ := s; obtain ⟨t1, t2, t3⟩ := t
 change 0 ≤ _ ∧ 0 ≤ _ ∧ _ ≤ _
 rw [left_affine _ _ i j f, right_affine _ _ i j f, height_affine _ _ i j f]
 refine ⟨add_nonneg (mul_nonneg p s1) (mul_nonneg q t1), add_nonneg (mul_nonneg p s2)
     (mul_nonneg q t2), ?_⟩
 nlinarith [mul_le_mul_of_nonneg_left s3 p, mul_le_mul_of_nonneg_left t3 q]
include u

private lemma mem_opposite_side (h : 0 ≤ left A B C y) (k : 0 ≤ right A B C y)
    (t : height A B C y = 1) :
    y ∈ segment ℝ A C := by
 let i := left A B C y; let j := right A B C y
 refine ⟨i, j, h, k, t, ?_⟩
 have Q := decompose u y
 change y-B = i • (A-B)+j • (C-B) at Q
 have R : i • B+j • B=B := by rw[←add_smul, show i+j=1 from t]; exact one_smul ..
 simp only [smul_sub] at Q; grind

private lemma inOpenTriangle (h : y ∈ convexHull ℝ ({B, A, C} : Set ℂ)) (l : y ∉ segment ℝ B A)
    (m : y ∉ segment ℝ B C) (p : y ∉ segment ℝ A C) :
    InOpenTriangle A B C y := by
 obtain ⟨i, j, k⟩ := triangle_bounds u h
 refine ⟨⟨lt_of_le_of_ne i (fun q => m (mem_right_side u q.symm j k)),
       lt_of_le_of_ne j (fun q => l (mem_right_side (cross_ne_zero_swap u) q.symm i ?_))⟩,
     lt_of_le_of_ne k (fun q => p (mem_opposite_side u i j q))⟩
 unfold height right at k ⊢; linarith

private lemma left_edge_bounds {x : ℂ} (l : x ∈ openSegment ℝ B A) :
 left A B C x > 0 ∧ right A B C x = 0 ∧ height A B C x < 1 := by
 obtain ⟨i, j, p, q, k, rfl⟩ := l
 rw [left_affine _ _ _ _ k, right_affine _ _ _ _ k, height_affine _ _ _ _ k]
 simp only [height, right, left_origin, left_third, left_first u, mul_zero, mul_one, zero_add,
     add_zero]
 exact ⟨q, trivial, by linarith⟩

end Bary
section
open Classical
variable {F : VertexSequence} (f : IsGenericPolygon F 3) (k : ℤ)
local notation "B" => F k
local notation "A" => F (k+1)
local notation "C" => F (k+2)
include f in
private lemma noncollinear : cross (A-B) (C-B) ≠ 0 :=
  f.noncollinear k _ _ (by omega) (by omega) (by omega)
include f
private lemma three_vertices (j : ℤ) : F j = B ∨ F j = A ∨ F j = C := by
 obtain ⟨t, p, q⟩ := f.exists_shift k j
 rw [← f.periodic.zsmul t j]
 obtain v|v|v : j + t • (3:ℤ)=k ∨ j+t • (3:ℤ)=k+1 ∨ j+t • (3:ℤ)=k+2 := by omega
 · exact Or.inl (congrArg _ v)
 · exact Or.inr (Or.inl (congrArg _ v))
 exact Or.inr (Or.inr (congrArg _ v))

lemma triangle_trace : trace F = segment ℝ B A∪segment ℝ A C∪segment ℝ C B := by
 ext x; constructor
 · rw [f.trace_eq_iUnion k]; intro v; obtain ⟨i, h₁, h₂⟩ := mem_iUnion₂.mp v
   obtain w|w|w : i=k ∨ i=k+1 ∨ i=k+2 := by obtain ⟨p,q⟩:=h₁; omega
   · exact Or.inl (Or.inl (w ▸ h₂))
   · left; right; rw [w] at h₂; exact (show F (k+1+1) = C from congrArg F (by omega)) ▸ h₂
   right; rw [w] at h₂; exact (show F (k+2+1) = B by rw [show k+2+1 = k+3 by omega, f.periodic k]) ▸ h₂
 rintro ((p|p)|p)
 · exact edge_subset_trace _ p
 · apply edge_subset_trace (k+1); exact (show segment ℝ A C = edge F (k+1) by unfold edge; rw[show k+1+1 = k+2 by omega]) ▸ p
 apply edge_subset_trace (k+2); exact (show segment ℝ C B = edge F (k+2) by unfold edge; rw[show k+2+1 = k+3 by omega, f.periodic k]) ▸ p

private lemma openTriangle_off_trace {x : ℂ} (h : InOpenTriangle A B C x) : x ∉ trace F := by
 rw [triangle_trace f k]; rintro ((p|p)|p)
 · exact notMem_left_side h.1 p
 · obtain ⟨i, j, a, b, e, rfl⟩ := p
   have Z : height A B C (i • A+j • C) = 1 := by
      rw [height_affine _ _ i j e, height_first (noncollinear f k)];
      rw [show height A B C C = (1 : ℝ) by unfold height right; rw [left_third, left_first (cross_ne_zero_swap (noncollinear f k)), zero_add]]; linarith
   exact h.2.ne Z
 exact notMem_right_side h.1 ((segment_symm ℝ B C) ▸ p)

end

variable {P : (n : ℤ)→VertexSequence→ℂ→Parity}
variable {F : VertexSequence} (f : IsGenericPolygon F 3) (T : IsWindingParity P)

@[instance_reducible] private def discreteParityTopology : TopologicalSpace Parity := ⊥
attribute [local instance] discreteParityTopology
local instance : DiscreteTopology Parity := ⟨rfl⟩
include f T
private lemma exterior_parity (k : ℤ) {z : ℂ} (t : right (F (k+1)) (F k) (F (k+2)) z < 0) :
    P 3 F z = 0 := by
 let A := F (k+1)
 let B := F k
 let C := F (k+2)
 let d := (cross (C-B) (A-B))⁻¹
 let ℓ : ℂ →L[ℝ] ℝ := (-d*(A-B).im) • Complex.reCLM + (d*(A-B).re) • Complex.imCLM
 have v (w : ℂ) : ℓ w = ℓ B-right A B C w := by
   change -d*(A-B).im*w.re+d*(A-B).re*w.im = -d*(A-B).im*B.re+d*(A-B).re*B.im-right A B C w
   dsimp only [right, left, sub_re, sub_im, cross, d]
   simp only [div_eq_mul_inv]; ring
 refine T.zero_of_separated f ⟨ℓ, ?_⟩
 change right A B C z < 0 at t
 intro i ; obtain h|h|h := three_vertices f k i <;> rw [h,v z]
 · change ℓ B < _; linarith
 · change ℓ A < _; rw [v A, show right A B C A = 0 from left_third]; linarith
 change ℓ C < _; rw[v C, show right A B C C = 1 from left_first (cross_ne_zero_swap (noncollinear f k))]; linarith

omit f T in
private lemma affine_pos {a b x y : ℝ} (s : a+b = 1) (c : 0 ≤ a) (d : 0 ≤ b) (h : 0 < x)
    (k : 0 < y) :
    0 < a*x+b*y := by
 rcases lt_or_eq_of_le c with c|c
 · exact add_pos_of_pos_of_nonneg (mul_pos c h) (mul_nonneg d k.le)
 rw [← c, zero_mul, zero_add]; exact mul_pos (by linarith) k

omit f T in
private lemma affine_lt_one {a b x y : ℝ} (s : a+b = 1) (c : 0 ≤ a) (d : 0 ≤ b) (h : x < 1)
    (k : y < 1) :
    a*x+b*y < 1 := by
 have K := affine_pos s c d (sub_pos.mpr h) (sub_pos.mpr k); linarith

private lemma parity_eq_in_triangle (k : ℤ) {u v : ℂ} (hu : InOpenTriangle (F (k+1)) (F k)
      (F (k+2)) u) (hv : InOpenTriangle (F (k+1)) (F k) (F (k+2)) v) :
    P 3 F u = P 3 F v := by
 let S := segment ℝ u v
 have l (z) (h : z ∈ S) : z ∉ trace F := by
   refine openTriangle_off_trace f k ?_
   obtain ⟨a, b, c, d, w, rfl⟩ := h
   refine ⟨⟨?_, ?_⟩, ?_⟩
   · rw [left_affine u v a b w]; exact affine_pos w c d hu.1.1 hv.1.1
   · rw [right_affine u v a b w]; exact affine_pos w c d hu.1.2 hv.1.2
   rw [height_affine u v a b w]; exact affine_lt_one w c d hu.2 hv.2
 exact IsPreconnected.constant (convex_segment ..).isPreconnected
   (show ContinuousOn (P 3 F) S from fun x k => (continuousAt_const.congr_of_eventuallyEq
       (T.locally_constant f (l _ k))).continuousWithinAt) (left_mem_segment ..)
   (right_mem_segment ..)

omit f T in
private lemma cross_eq_right_mul_cross {A B C x : ℂ} (d : cross (A-B) (C-B) ≠ 0) :
 cross (A-B) (x-B) = right A B C x * cross (A-B) (C-B) := by
 rw [right, left, cross_skew (x-B), cross_skew (C-B), neg_div_neg_eq, div_mul_cancel₀ _ d]

omit f T in
private lemma parity_succ_eq_one {x y z : Parity} (b : x = z) (c : y = z+1) (p : x = 0) :
    y = 1 := by
  subst x; subst y; rw[p]; decide +revert

omit f T in
private lemma parity_pred_eq_one {x y z : Parity} (b : x = z+1) (c : y = z) (p : x = 0) :
    y = 1 := by
 subst x; subst y; apply add_right_cancel (b := (1 : Parity))
 rw[p, show (1 : Parity)+1 = 0 by decide +revert]

lemma triangle_parity {k y}
 (h : y ∈ convexHull ℝ ({F k, F (k+1), F (k+2)} : Set ℂ)) (n : y ∉ trace F) : P 3 F y = 1 := by
 let A := F (k+1)
 let B := F k
 let C := F (k+2)
 have U : y ∉ segment ℝ B A ∧ y ∉ segment ℝ B C ∧ y ∉ segment ℝ A C := by
   rw [triangle_trace f k] at n
   exact ⟨fun v => n (Or.inl (Or.inl v)), fun v => n (Or.inr ((segment_symm ℝ B C) ▸ v)),
       fun v => n (Or.inl (Or.inr v))⟩
 have d : cross (A-B) (C-B) ≠ 0 := noncollinear f k
 obtain ⟨p, r⟩ := T.edge_jump 3 F f
 let t := (2⁻¹ : ℝ) • B+(2⁻¹ : ℝ) • A
 have m : t ∈ openSegment ℝ B A := ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
 obtain ⟨l, q, s⟩ := left_edge_bounds d m
 let W (i : ℝ) : ℂ := (1-i)• t+i • C
 have eq (i : ℝ) : right A B C (W i) = i := by
    rw [show right A B C (W i) = (1-i)*_+i*_ from right_affine _ _ _ _ (show 1-i+i =
          1 from by linarith)]
    rw [q, show right A B C C = 1 from left_first (cross_ne_zero_swap d)]; ring
 let θ := cross (A-B) (C-B)
 have k₀(i:ℝ) : cross (A-B) (W i-B) = i*θ := by rw [cross_eq_right_mul_cross d,eq]
 have c : Continuous W := by unfold W; fun_prop
 have v : W 0 = t := by simp [W]
 obtain ⟨ε, e, j⟩ := Metric.mem_nhds_iff.mp (show _ from (c.continuousAt (v.symm ▸ r k t m)))
 obtain ⟨z, a, x⟩ := exists_between (lt_min e zero_lt_one)
 let X := W z
 let X' := W (-z)
 have g : InOpenTriangle A B C X := by
    refine ⟨⟨?_, (eq z).symm ▸ a⟩, ?_⟩
    · change 0 < left A B C ((1-z)•t+z • C)
      rw [left_affine _ _ _ _ (by ring), left_third]; nlinarith [(lt_min_iff.mp x).2]
    change height A B C ((1-z)•t+z • C) < 1
    rw [height_affine _ _ _ _ (by ring), show height A B C C = 1 from (show _ by unfold height; rw[left_third, right, left_first (cross_ne_zero_swap d)]; ring)]
    nlinarith [(lt_min_iff.mp x).2]
 have w : P 3 F X' = 0 := exterior_parity f T k (show right A B C X' < 0 from by change right _ _ _ (W _) < 0; rw [eq]; linarith)
 have r1 := j (mem_ball_zero_iff.mpr (show ‖z‖ < ε from by rw[Real.norm_eq_abs, abs_of_pos a]; exact (lt_min_iff.mp x).1))
 have r2 := j (mem_ball_zero_iff.mpr (show ‖-z‖ < ε from by rw[norm_neg, Real.norm_eq_abs, abs_of_pos a]; exact (lt_min_iff.mp x).1))
 rw [parity_eq_in_triangle f T k (inOpenTriangle d h U.1 U.2.1 U.2.2) g]
 rcases lt_or_gt_of_ne d with d|d
 · exact parity_succ_eq_one (r2.1 (by change 0 < cross (A-B) (X'-B); rw[k₀];exact mul_pos_of_neg_of_neg (neg_neg_of_pos a) d)) (r1.2 (by rw[k₀]; exact mul_neg_of_pos_of_neg a d)) w
 exact parity_pred_eq_one (r2.2 (by rw[k₀]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos a) d)) (r1.1 (by rw[k₀];exact mul_pos a d)) w

end

end OAI.Topology.Schoenflies.EarDecomposition

namespace OAI.Topology.Schoenflies.EarDecomposition

open Set Function Filter _root_.Topology Metric Module Complex
open scoped ContDiff NNReal _root_.Topology Function Complex Real
noncomputable section

open BarycentricCoordinates
section
variable {F : VertexSequence} {n : ℤ} (f : IsGenericPolygon F n)

private def vertices (F : VertexSequence) := range F

private def endpointPairs (F : VertexSequence) := range fun i : ℤ => (F i, F (i+1))

include f
private lemma finite_vertices : (vertices F).Finite := ((finite_Ico 0 n).image F).subset (by
 intro x h; obtain ⟨j, rfl⟩ := h
 obtain ⟨k,h⟩:= f.exists_shift 0 j; exact ⟨j+k • n,(by simpa using h),f.periodic.zsmul k j⟩)

omit f in
private lemma mem_vertices (_f : IsGenericPolygon F n) (i : ℤ) : F i ∈ vertices F :=
  mem_range_self _

private lemma vertex_notMem_edge {i j : ℤ} (m : F i ≠ F j) (v : F i ≠ F (j+1)) :
    F i ∉ edge F j := by
 rw [edge,←insert_endpoints_openSegment]; rintro (h|h|h)
 · exact m h
 · exact v h
 exact f.vertex_notMem_openEdge i j h

-- Far corner chosen once.
private lemma exists_exposed_vertex :
    ∃ (L : ℂ →L[ℝ] ℝ) (i : ℤ), ∀ p : ℤ, F p ≠ F i→L (F p) < L (F i) := by
 let V := vertices F
 let Sh := (fun (p : ℂ × ℂ) => (p.1.re-p.2.re)/(p.2.im-p.1.im)) '' (V ×ˢ V)
 obtain ⟨r, h⟩ :=
   (((finite_vertices f).prod (finite_vertices f)).image
       (fun (p : ℂ × ℂ) => (p.1.re-p.2.re)/(p.2.im-p.1.im))).exists_notMem
 let L := Complex.reCLM+r • Complex.imCLM
 obtain ⟨x, i, m⟩ := Finset.exists_max_image (finite_vertices f).toFinset L (by obtain ⟨x, h⟩ : V.Nonempty := ⟨F 0, mem_vertices f _⟩; exact ⟨x, (finite_vertices f).mem_toFinset.mpr h⟩)
 obtain ⟨j, e⟩ := (finite_vertices f).mem_toFinset.mp i
 refine ⟨L, j, fun p k => ?_⟩
 rw [e]
 refine (lt_of_le_of_ne (m (F p) ((finite_vertices f).mem_toFinset.mpr (mem_vertices f _))) ?_)
 intro d
 change (F p).re+r*(F p).im = x.re+r*x.im at d
 apply h
 have l : x.im-(F p).im ≠ 0 := fun l => k (by
   have m : x.im = (F p).im := sub_eq_zero.mp l; rw[m] at d
   rw [e]; exact Complex.ext (by linarith) m.symm)
 exact ⟨(F p, x), ⟨mem_vertices f _, e ▸ mem_vertices f j⟩, (div_eq_iff l).2 (by linarith)⟩

variable (k : ℤ)
local notation "B" => F k
local notation "A" => F (k+1)
local notation "C" => F (k+n-1)
include f in
private lemma incidentEdges (p : 4 ≤ n) : IncidentEdges B A C (vertices F) (endpointPairs F) := by
 have nB : B ≠ C := f.distinct_vertices _ _ (by omega) (by omega)
 have nA : A ≠ C := f.distinct_vertices _ _ (by omega) (by omega)
 let d := f.noncollinear_of_distinct (f.adjacent_ne k) nB nA
 have id (z : ℤ) (h : z ≥ k) (v : z < k+n) (x : ℤ) (w : x ≥ k) (k' : x < k+n) :
     F x = F z ↔ x = z := by
    refine ⟨?_, fun t => congrArg F t⟩
    intro t; by_contra q; obtain q|q := lt_or_gt_of_ne q
    · exact f.distinct_vertices _ _ q (by omega) t
    exact f.distinct_vertices _ _ q (by omega) t.symm
 have U (p : ℂ) (d' : p ∈ vertices F) (q : height A B C p = 1) : p = A ∨ p = C := by
    obtain ⟨i, rfl⟩ := d'
    by_contra! l
    have χ := collinear_of_height d q
    exact f.noncollinear_of_distinct l.1.symm nA l.2 χ
 refine ⟨d, finite_vertices f, ?_, ?_, U, ?_⟩
 · rintro x y ⟨j, e⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact ⟨mem_vertices f _, mem_vertices f _⟩
 · rintro x y ⟨j, e⟩
   obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
   obtain ⟨z, h⟩ := f.exists_shift k j
   let q := j+z • n
   rw [show segment ℝ (F j) (F (j+1)) = segment ℝ (F q) (F (q+1)) from ((edge_periodic f).zsmul z
         j).symm]
   by_cases m : q = k
   · rw [m]; exact Or.inl (subset_refl _)
   have C0 : C = F (k+n-1) := rfl
   have h0 : k < q := lt_of_le_of_ne h.1 (Ne.symm m)
   have h1 : q < k+n := h.2
   have e : segment ℝ C B = edge F (k+n-1) := by
     unfold edge; rw [show k+n-1+1 = k+n by omega, f.periodic]
   by_cases r : q = k+n-1
   · right; left; rw [r, segment_symm ℝ B C, e]
   have Q : F q ≠ B := fun e => m ((id k le_rfl (by omega) q h0.le h1).mp e)
   have N : F (q+1) ≠ B :=
     fun e => (show q+1 ≠ k by omega) ((id k le_rfl (by omega) (q+1) (by omega) (by omega)).mp e)
   right;right
   constructor
   · intro x h v
     rw [←insert_endpoints_openSegment] at h
     rcases h with h|h|h
     · exact False.elim (vertex_notMem_edge f (Ne.symm Q) (Ne.symm N) (h ▸ v))
     · exact h
     exact (f.notMem_other_edge h (Ne.symm Q) v).elim
   intro x h v
   have l : x ∈ edge F (k+n-1) := e ▸ (segment_symm ℝ B C▸h)
   rw [edge, ← insert_endpoints_openSegment] at l
   rcases l with l|l|l
   · exact l
   · have l : x=B := by have l : x=F (k+n-1+1) := l; rwa [show k+n-1+1=k+n by omega,f.periodic] at l
     exact (vertex_notMem_edge f (Ne.symm Q) (Ne.symm N) (l▸v)).elim
   refine False.elim (f.notMem_other_edge l ?_ v)
   exact fun l => r ((id (k+n-1) (by omega) (by omega) q (by omega) h1).mp l.symm)
 rintro x y ⟨j, e⟩ ⟨a, b⟩
 obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
 obtain ⟨i, s, t⟩ := f.exists_shift k j; let w := j+i • n
 have r : k ≤ w := s
 have v : w < k+n := t
 have f₁ : F w = F j := f.periodic.zsmul i j
 have f₂ : F (w+1)=F (j+1) := by rw [show w+1=j+1+i • n from by unfold w; omega]; exact f.periodic.zsmul i (j+1)
 rw [←f₁] at a
 rw [←f₂] at b
 have o (j : ℤ)(r : k ≤ j)(v : j < k+n)(a : height A B C (F j) = 1) : j = k+1 ∨ j = k+n-1 :=
   (U _ (mem_vertices f j) a).imp ((id (k+1) (by omega) (by omega) j r v).mp)
     ((id (k+n-1) (by omega) (by omega) j r v).mp)
 have m := o w r v a
 by_cases h : w = k+n-1
 · have e : F (w+1) = B := (congrArg F (show w+1 = k+n from by omega)).trans (f.periodic k)
   rw [e, height, right, left_origin, left_origin] at b; linarith
 have q := o (w+1) (by omega) (by omega) b; omega
local notation "T" => (cross (A-B) (C-B))
private lemma cross_eq_right_mul {x : ℂ} (v : 4 ≤ n) : cross (A-B) (x-B) = right A B C x * T := by
 have s := incidentEdges f k v
 rw[right, left, cross_skew (x-B), cross_skew (C-B), neg_div_neg_eq,
     div_mul_cancel₀ _ s.noncollinear]

private lemma off_incident_edges {x : ℂ} (h : right A B C x < 0) :
    x ∉ segment ℝ B A ∧ x ∉ segment ℝ B C := by
 have d :=
   f.noncollinear_of_distinct (f.distinct_vertices k (k+n-1) (by linarith [f.three_le]) (by omega))
     (f.adjacent_ne k)
      (show C ≠ A from fun r => f.distinct_vertices (k+1) (k+n-1) (by linarith [f.three_le]) (by omega) r.symm)
 constructor <;> rintro ⟨i, j, a, b, c, rfl⟩
 · rw [right_affine _ _ _ _ c] at h; unfold right at h; rw [left_third, left_origin] at h; linarith
 · rw [right_affine _ _ _ _ c] at h; unfold right at h; rw [left_origin, left_first d] at h; linarith

private lemma exists_corner_neighborhood (_h : 4 ≤ n) :
   ∃ δ > (0 : ℝ), ∀z ∈ ball B δ, z ∈ trace F → z ∈ segment ℝ B A ∪ segment ℝ B C := by
 let s := ⋃ i ∈ Set.Ioo k (k+n-1), edge F i
 have u : IsCompact s := (finite_Ioo ..).isCompact_biUnion fun i _ => by
    rw [edge, segment_eq_image_lineMap]; exact isCompact_Icc.image (by rw [show (AffineMap.lineMap (F i) (F (i+1)) : ℝ→ℂ) = (fun t => (1-t)• F i+t • F (i+1)) from funext fun t => AffineMap.lineMap_apply_module ..]; fun_prop)
 have p : B ∉ s := by
   intro H; obtain ⟨i, ⟨i0, i1⟩, e⟩ := mem_iUnion₂.mp H
   exact vertex_notMem_edge f (f.distinct_vertices _ _ i0 (by omega))
     (f.distinct_vertices _ _ (by omega) (by omega)) e
 obtain ⟨δ, d, b⟩ := Metric.mem_nhds_iff.mp (u.isClosed.isOpen_compl.mem_nhds p)
 refine ⟨δ, d, ?_⟩
 intro z c v; rw [f.trace_eq_iUnion k] at v
 obtain ⟨i, h, e⟩ := mem_iUnion₂.mp v
 rcases h.1.eq_or_lt with k0|k0
 · exact Or.inl (k0.symm ▸ e)

 by_cases m : i = k+n-1
 · refine Or.inr ?_; rw [segment_symm]; refine (?_ : segment ℝ C B = edge F i) ▸ e
   subst i; unfold edge; rw [show k+n-1+1 = k+n by omega, f.periodic]
 exact False.elim ((b c : z ∉ s) (mem_iUnion₂.mpr ⟨i, ⟨k0, by have o := h.2; omega⟩, e⟩))

variable {P : (n : ℤ)→VertexSequence→ℂ→Parity} (p : IsWindingParity P)

omit f in
private lemma weighted_lt {x y z : ℝ} (a b : ℝ) (u : 0 < a+b) (d : 0 ≤ a) (e : 0 ≤ b) (h : x < y)
    (g : x < z) :
    (a+b)*x < a*y+b*z := by
 rcases d.eq_or_lt with d|d
 · rw [←d] at u ⊢; simp only [zero_add, zero_mul] at u ⊢; exact mul_lt_mul_of_pos_left g u
 nlinarith [mul_le_mul_of_nonneg_left g.le e, mul_lt_mul_of_pos_left h d]

@[implicit_reducible] local instance parityTopology : TopologicalSpace Parity := ⊥
local instance : DiscreteTopology Parity:=⟨rfl⟩
include p
private lemma parity_constant (s : Set ℂ) (h : IsPreconnected s) (w : ∀x ∈ s, x ∉ trace F) {x y : ℂ}
    (u : x ∈ s) (v : y ∈ s) :
    P n F x = P n F y :=
  h.constant (show ContinuousOn _ _ from fun _x j => ContinuousAt.continuousWithinAt
      (continuousAt_const.congr_of_eventuallyEq (p.locally_constant f (w _ j)))) u v

variable (L : ℂ→L[ℝ]ℝ) (i : ∀ j, F j ≠ F k → L (F j) < L (F k)) (v : 4 ≤ n)

private def interpolate (x y : ℂ) (t : ℝ) := (1-t) • x+t • y

omit f p in
private lemma eventually_interpolate_mem {x y : ℂ} {U : Set ℂ} (o : U ∈ 𝓝 x) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, interpolate x y t ∈ U ∧ 0 < t ∧ t < 1 := by
 have m : interpolate x y 0=x := by simp[interpolate]
 have k : Continuous (interpolate x y) := by unfold interpolate; fun_prop
 have P : ∀ᶠ t : ℝ in 𝓝 0, interpolate x y t ∈ U := k.continuousAt (m.symm ▸ o)
 filter_upwards [P.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
     (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with y a b
   c
 exact ⟨a, b, c⟩

private theorem parity_eq_in_cone {δ : ℝ} (h : ∀x ∈ ball B δ, x ∈ trace F→x ∈
      segment ℝ B A∪segment ℝ B C)
     {x y : ℂ} (hx : x ∈ ball B δ) (hy : y ∈ ball B δ) (k₁ : InOpenCone A B C x)
       (k₂ : InOpenCone A B C y) : P n F x = P n F y := by
 refine parity_constant f p (segment ℝ x y) (convex_segment ..).isPreconnected ?_
   (left_mem_segment ..) (right_mem_segment ..)
 intro z w t; have hz := h z ((convex_ball B δ).segment_subset hx hy w) t
 obtain ⟨a, b, c, d, u, rfl⟩ := w
 have g : InOpenCone A B C (a • x+b • y) := by
   constructor
   · rw[left_affine _ _ _ _ u]; exact (by simpa using weighted_lt a b (by linarith) c d k₁.1 k₂.1)
   · rw[right_affine _ _ _ _ u]; exact (by simpa using weighted_lt a b (by linarith) c d k₁.2 k₂.2)
 exact hz.elim (notMem_left_side g) (notMem_right_side g)

private lemma parity_eq_below {δ : ℝ} (h : ∀x ∈ ball B δ, x ∈ trace F→x ∈
      segment ℝ B A∪segment ℝ B C)
     {x y : ℂ} (hx : x ∈ ball B δ) (hy : y ∈ ball B δ) (k₁ : right A B C x < 0)
       (k₂ : right A B C y < 0) : P n F x = P n F y := by
 refine parity_constant f p (segment ℝ x y) (convex_segment ..).isPreconnected ?_
   (left_mem_segment ..) (right_mem_segment ..)
 intro z w t; have hz := h z ((convex_ball ..).segment_subset hx hy w) t
 obtain ⟨a, b, c, d, u, rfl⟩ := w
 have q : right A B C (a • x+b • y) < 0 := by
    rw [right_affine x y a b u]
    have Q := weighted_lt a b (show 0 < a+b by linarith) c d (neg_pos.mpr k₁) (neg_pos.mpr k₂); linarith
 exact hz.elim (off_incident_edges f k q).1 (off_incident_edges f k q).2

include i v

private lemma exists_exterior_near_vertex {δ : ℝ} (q : 0 < δ) :
    ∃ x ∈ ball B δ, right A B C x < 0 ∧ P n F x = 0 := by
 let U (t : ℝ) := (1+t) • B - t • C
 have k' : U 0=B := by simp [U]
 have b' : Continuous U := by unfold U; fun_prop
 have K : ∀ᶠ t in 𝓝 0, U t ∈ ball B δ := b'.continuousAt (k'.symm ▸ Metric.ball_mem_nhds _ q)
 obtain ⟨t, m, h⟩ :=
   ((K.filter_mono nhdsWithin_le_nhds).and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 <
         t from self_mem_nhdsWithin)).exists
 have g : U t=(1+t) • B + (-t) • C := by simp [U,sub_eq_add_neg,neg_smul]
 use U t, m
 constructor
 · rw[g, right_affine _ _ _ _ (by ring), right, left_origin, right,
       left_first (cross_ne_zero_swap (incidentEdges f k v).noncollinear)]
   linarith
 refine p.zero_of_separated f ⟨L, fun j => ?_⟩
 have Q : L (F j) ≤ L B := by
     by_cases h : F j = B
     · rw [h]
     exact (i j h).le
 apply Q.trans_lt
 rw [g, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
 nlinarith [i (k+n-1) (Ne.symm (f.distinct_vertices k (k+n-1) (by omega) (by omega)))]

private lemma parity_one_in_cone :
    ∃ δ > (0 : ℝ), ∀ x ∈ ball B δ, InOpenCone A B C x → P n F x = 1 := by
 obtain ⟨r, b, t⟩ := exists_corner_neighborhood f k v
 obtain ⟨z, q, l, d⟩ := exists_exterior_near_vertex f k p L i v b
 obtain ⟨m, e, h, h'⟩ :=
   (eventually_interpolate_mem (x := B) (y := A) (U := ball B r) (Metric.ball_mem_nhds B b)).exists
 let V := interpolate B A m
 have Vc : V ∈ ball B r := e
 have l₀ : V ∈ openSegment ℝ B A := ⟨1-m, m, by linarith, h, by ring, rfl⟩
 have L₁ : 0 < left A B C V := by
   calc 0 < m := h
        _ = _ := ?_
   rw [show V = (1-m)•B+m•A from rfl, left_affine _ _ _ _ (by ring), left_origin, left_first (incidentEdges f k v).noncollinear]; ring
 have L₂ : right A B C V = 0 := by
    rw [show V = (1-m)•B+m•A from rfl, right_affine _ _ _ _ (by ring), show right A B C B = 0 from left_origin, show right A B C A = 0 from left_third]; ring
 obtain ⟨w, W⟩ := p.edge_jump n F f
 let H := interpolate V C
 have rightt (x : ℝ) : right A B C (H x) = x := by
    rw [show H x = (1-x)•V+x•C from rfl, right_affine _ _ _ _ (by ring), L₂,
      show right A B C C = 1 from left_first (cross_ne_zero_swap (incidentEdges f k v).noncollinear)]; ring
 have Hy : Continuous H := by unfold H interpolate; fun_prop
 have H0 : H 0=V:= by simp[H,interpolate]
 have rig (x:ℝ) : cross (A-B) (H x-B)= x*T := by rw [cross_eq_right_mul f k v,rightt]
 have Bump :
     ∀ᶠ x in 𝓝 (0 : ℝ), (H x ∈ ball B r ∧ (0 < x*T → P n F (H x) = w) ∧
         (x*T < 0 →P n F (H x) = w+1)) := by
     filter_upwards [(show ∀ᶠ x in 𝓝 (0 : ℝ), H x ∈ ball B r from Hy.continuousAt
           (H0.symm ▸ isOpen_ball.mem_nhds Vc)),
          Hy.continuousAt.eventually (p:=fun x=> (0<cross (A-B) (x-B)→P n F x=w) ∧ (cross (A-B) (x-B)<0→P n F x=w+1)) (by rw [H0]; exact W k V l₀)] with x hx v
     rwa [←rig, and_iff_right hx]
 obtain ⟨ε, c, f⟩ := Metric.mem_nhds_iff.mp Bump
 obtain ⟨u, U, u₁⟩ := exists_between (lt_min c zero_lt_one)
 let X := H u
 let Y := H (-u)
 obtain ⟨px, p1, p0⟩ := f (mem_ball_zero_iff.mpr (show ‖u‖ < ε from by rw[Real.norm_eq_abs, abs_of_pos U]; exact (lt_min_iff.mp u₁).1))
 obtain ⟨py, q1, q0⟩ := f (mem_ball_zero_iff.mpr (show ‖-u‖ < ε from by rw[norm_neg, Real.norm_eq_abs, abs_of_pos U]; exact (lt_min_iff.mp u₁).1))
 have e₂ : P n F Y = 0 := (parity_eq_below (f := (‹IsGenericPolygon F n›)) k p t py q (by rw[rightt]; linarith) l).trans d
 have X₀ : P n F X = 1 := by
    rcases lt_or_gt_of_ne (incidentEdges ‹IsGenericPolygon F n› k v).noncollinear with H|H
    · rw [show X = _ from rfl, p0 (mul_neg_of_pos_of_neg U H), ← q1 (mul_pos_of_neg_of_neg (by linarith : -u < 0) H), e₂]; decide +revert
    have D := p1 (mul_pos U H); have N := q0 (mul_neg_of_neg_of_pos (by linarith : -u < 0) H)

    have BUMP : ∀ w:Parity, w+1=0 →w=1 := by decide
    exact D.trans (BUMP _ (N.symm.trans e₂))
 have Y₀ : InOpenCone A B C X := by
   refine ⟨?_, ?_⟩
   · change 0 < left A B C ((1-u)•V+u • C)
     rw [left_affine _ _ _ _ (by ring), left_third]; nlinarith [(lt_min_iff.mp u₁).2]
   change 0 < right A B C (H u); rwa [rightt]
 exact ⟨r, b, fun y z h => (parity_eq_in_cone ‹IsGenericPolygon F n› k p t z px h Y₀).trans X₀⟩

omit p L i v in
omit f in
private lemma off_trace_of_offEdges (_f : IsGenericPolygon F n) (z : ℂ)
    (h : OffEdges (endpointPairs F) z) :
    z ∉ trace F := by
 intro x; obtain ⟨i, w⟩ := mem_iUnion.mp x
 exact h _ _ (mem_range_self i) w

private lemma parity_one_on_ray {x : ℂ} (h : ∀ z ∈ openSegment ℝ B x, InOpenTriangle A B C z ∧
      OffEdges (endpointPairs F) z) :
 ∀ y ∈ openSegment ℝ B x, P n F y = 1 := by
 obtain ⟨δ, d, o⟩ := parity_one_in_cone f k p L i v
 obtain ⟨q, hq, s, t⟩ :=
   (eventually_interpolate_mem (x := B) (y := x) (Metric.ball_mem_nhds _ d)).exists
 have H : interpolate B x q ∈ openSegment ℝ B x := ⟨1-q, q, by linarith, s, by ring, rfl⟩
 intro y hx
 refine (parity_constant f p (openSegment ℝ B x) (convex_openSegment ..).isPreconnected
     (fun x j => off_trace_of_offEdges f x (h _ j).2) hx H).trans ?_
 exact o _ hq (h _ H).1.1

private lemma exists_interior_diagonal :
    ∃ x y : ℤ, x+1 < y ∧ y+1 < x+n ∧ IsInteriorDiagonal (P n F) F x y := by
 rcases exists_clear_diagonal (incidentEdges f k v) with c|⟨z,h,d,H⟩
 · refine ⟨k+1,k+n-1,by omega,?_ ,?_⟩ -- Need cyclic bound y+1 < (k+1)+n true.
   · omega
   intro z e
   obtain ⟨l, g, m⟩ := c z e
   let t := insert z (openSegment ℝ B z)
   let y := midpoint ℝ B z
   have h : y ∈ openSegment ℝ B z := midpoint_mem_openSegment _ _
   refine ⟨off_trace_of_offEdges f z g, (parity_constant f p t
       ((convex_openSegment ..).isPreconnected.subset_closure (subset_insert ..)
         (insert_subset (segment_subset_closure_openSegment (right_mem_segment ..)) subset_closure))
       ?_ (mem_insert ..) (mem_insert_of_mem _ h)).trans (parity_one_on_ray f k p L i v m y h)⟩
   rintro w (e|a)
   · exact e ▸ off_trace_of_offEdges f _ g
   exact off_trace_of_offEdges f _ (m _ a).2
 obtain ⟨j, rfl⟩ := h; obtain ⟨l, s, t⟩ := f.exists_shift k j
 let q := j+l • n
 have d0 : k ≤ q := s; have d1 : q < k+n := t
 have Q : F q = F j := f.periodic.zsmul l j
 have e :
     ∀ x ∈ openSegment ℝ B (F q), InOpenTriangle A B C x ∧ OffEdges (endpointPairs F) x :=
       Q.symm ▸ H
 have J₁ : F q ≠ F k := fun e => notMem_left_side d.1 (Q ▸ (?_ : F q ∈ segment ℝ B A))
 · have J₂ : F q ≠ A := fun h => notMem_left_side d.1 ((Q.symm.trans h).symm ▸ right_mem_segment ..)
   have J₃ : F q ≠ C :=
     fun h => notMem_right_side d.1 ((Q.symm.trans h).symm ▸ right_mem_segment ..)
   have l : k < q := d0.lt_of_ne (fun e => J₁ (e ▸ rfl))
   have r : q ≠ k+1 := fun h => J₂ (congrArg F h)
   have u : q ≠ k+n-1 := fun h => J₃ (congrArg F h)
   refine ⟨k,
       q, by omega, by omega, fun w h => ⟨off_trace_of_offEdges f _ (e _ h).2, parity_one_on_ray f k p L i v e _ h⟩⟩
 rw[e]; exact left_mem_segment ..
end

theorem hasInteriorDiagonals : HasInteriorDiagonals := by
 intro P p F n f v
 obtain ⟨L, k, i⟩ := exists_exposed_vertex f
 exact exists_interior_diagonal f k p L i v

end

end OAI.Topology.Schoenflies.EarDecomposition

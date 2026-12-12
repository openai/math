import Mathlib.Topology.MetricSpace.HausdorffDimension
import OAI.Topology.Schoenflies.WindingNumber

/-!
The winding parity of a polygon split along a diagonal is the sum of the two subpolygon parities off
their edges. A shortest interior diagonal cuts off an ear.
-/

namespace OAI.Topology.Schoenflies.EarDecomposition

open Set Function Filter _root_.Topology
noncomputable section
section
variable {n i j k a b : ℤ} {F G P Q : VertexSequence}

def subpolygon (F : VertexSequence) (a b : ℤ) (i : ℤ) := F (a+(i-a)%(b-a+1))

lemma isSubpolygon_subpolygon (_e : a+1 < b) : IsSubpolygon F (subpolygon F a b) a b := by
  constructor
  · intro i
    unfold subpolygon
    rw [show i+(b-a+1)-a = i-a+(b-a+1) by omega, Int.add_emod_right]
  intro i h j; unfold subpolygon; rw [Int.emod_eq_of_lt (by omega) (by omega), show a+(i-a) = i by omega]

namespace IsSubpolygon
variable (v : IsSubpolygon F P a b)
include v
lemma openEdge_eq (l : a ≤ i) (r : i < b) : openEdge P i = openEdge F i := by
  rw [openEdge, v.2 l r.le, v.2 (by omega) (by omega : i+1 ≤ b)]

lemma closing_vertex (e : a ≤ b) : P (b+1) = F a := by
  rw [show b+1 = a+(b-a+1) by omega, v.1, v.2 (le_refl _) e]

lemma vertex_in_interval (e : a+1 < b) (i) : ∃ j ∈ Icc a b, P i = F j := by
  obtain ⟨m, ⟨l, r⟩, -⟩ := existsUnique_add_zsmul_mem_Ico (by omega : 0 < b-a+1) i a
  exact ⟨_, ⟨l, by omega⟩, (v.1.zsmul m i |>.symm).trans (v.2 l (by omega))⟩

lemma vertices_ne (f : IsGenericPolygon F n) (l : a+1 < b) (r : b < a + n) (u : i < j)
    (w : j < i + (b-a+1)) :
    P i ≠ P j := by
  -- Simultaneous shift i to fundamental [a,b].
  obtain ⟨p, ⟨I, H⟩, -⟩ := existsUnique_add_zsmul_mem_Ico (by omega : 0 < b-a+1) i a
  let h := b-a+1
  let I' := i+p•h
  let J := j+p•h
  have u' : I' < J := add_lt_add_left u _; have w' : J < I'+h := by
    dsimp only [I', J, h]; omega
  change a ≤ I' at I; have Q : I' ≤ b:= by dsimp only [I',h]; omega
  rw [←v.1.zsmul p i, ←v.1.zsmul p j]
  change P I' ≠ P J
  rcases le_or_gt J b with g|g
  · rw [v.2 I Q, v.2 (I.trans u'.le) g]; exact f.distinct_vertices _ _ u' (by omega)
  have R : a≤J-h:=by dsimp only [h]; omega
  have R' : J-h < I':= by omega
  rw [← v.1.sub_eq J, v.2 I Q, v.2 R (R'.trans_le Q).le]
  exact (f.distinct_vertices _ _ R' (by omega)).symm
lemma isGenericPolygon (f : IsGenericPolygon F n) (g : DiagonalIn F a b (trace F)ᶜ) (l : a+1 < b)
    (r : b < a + n) :
    IsGenericPolygon P (b-a+1) where
 three_le:=by omega
 periodic := v.1
 distinct_vertices := fun _ _ => v.vertices_ne f l r
 noncollinear := fun i j k u w z => by
   obtain ⟨I, e, E⟩ := v.vertex_in_interval l i; obtain ⟨J, q, S⟩ := v.vertex_in_interval l j; obtain ⟨K, h, R⟩ := v.vertex_in_interval l k
   have h₁ := v.vertices_ne f l r u (w.trans z); have h₂ := v.vertices_ne f l r (u.trans w) z
   have h₃ := v.vertices_ne f l r w (show k < j + (b-a+1) from by omega)
   rw [E, S] at h₁; rw [E, R] at h₂; rw [S, R] at h₃; rw [S, R, E]; exact f.noncollinear_of_distinct h₁ h₂ h₃
 disjoint_openEdges := fun i j u w => by
   obtain ⟨p, ⟨I, J⟩, -⟩ := existsUnique_add_zsmul_mem_Ico (by omega : 0 < b-a+1) i a
   obtain ⟨q, ⟨S, T⟩, -⟩ := existsUnique_add_zsmul_mem_Ico (by omega : 0 < b-a+1) j a
   let K := i+p•(b-a+1); let L := j+q•(b-a+1)
   change a ≤ K at I; change K < a + (b-a+1) at J
   change a ≤ L at S; change L < a + (b-a+1) at T
   have c:P K ≠ P L:= by unfold K L; rw [v.1.zsmul,v.1.zsmul]; exact v.vertices_ne f l r u w
   have shift (z k:ℤ): openEdge P z= openEdge P (z+k • (b-a+1)):= by rw [openEdge,openEdge, show z+k•(b-a+1)+1=z+1+k•(b-a+1) by abel,v.1.zsmul, v.1.zsmul]
   have X : openEdge P b= openSegment ℝ (F a) (F b):= by unfold openEdge; rw [v.closing_vertex (by omega),v.2 (by omega) (le_refl _),openSegment_symm]
   have Z (i) (u : a ≤ i)(w : i < b) : Disjoint (openEdge F i) (openEdge P b) :=
     Set.disjoint_left.mpr (fun x k p => g (X ▸ p) (openEdge_subset_trace _ k))
   rw [shift i p, shift j q]; change Disjoint (openEdge P K) (openEdge P L)
   rcases lt_or_eq_of_le (show K≤ b from by omega) with h|h
   · rw [v.openEdge_eq I h]
     rcases lt_or_eq_of_le (show L≤ b from by omega) with s|s
     · rw [v.openEdge_eq S s]
       rw [v.2 I h.le, v.2 S s.le] at c
       exact f.disjoint_edges c
     rw [s]; exact Z K I h
   rcases lt_or_eq_of_le (show L≤ b from by omega) with s|s
   · rw [v.openEdge_eq S s, h]; exact (Z L S s).symm
   rw [h, s] at c; exact (c rfl).elim

end IsSubpolygon

end
open Set Function Filter _root_.Topology
section
variable {n i j a b : ℤ} {F G P Q : VertexSequence}

def openArc (F : VertexSequence) (a b : ℤ) : Set ℂ :=
  (⋃ i ∈ Ico a b, openEdge F i) ∪ (F '' (Set.Ioo a b))

lemma openArc.subset_trace : openArc F a b ⊆ trace F := by
 unfold openArc; refine union_subset (iUnion₂_subset fun i _ => openEdge_subset_trace i) ?_
 rintro x ⟨i, h, rfl⟩; exact vertex_mem_trace i

structure DiagonalSplit (F : VertexSequence) (n : ℤ) (P Q : VertexSequence) (a b : ℤ) : Prop where
  left_nontrivial : a+1 < b
  right_nontrivial : b+1 < a + n
  generic : IsGenericPolygon F n
  diagonal_off_trace : DiagonalIn F a b (trace F)ᶜ
  left_subpolygon : IsSubpolygon F P a b
  right_subpolygon : IsSubpolygon F Q b (a+n)

namespace DiagonalSplit
variable (e : DiagonalSplit F n P Q a b)

abbrev generic_left : IsGenericPolygon P (b-a+1) :=
  e.left_subpolygon.isGenericPolygon e.generic e.diagonal_off_trace e.left_nontrivial
    (by linarith [e.right_nontrivial])

abbrev generic_right : IsGenericPolygon Q (a+n-b+1) :=
  e.right_subpolygon.isGenericPolygon e.generic
    (by unfold DiagonalIn; rw [e.generic.periodic, openSegment_symm]; exact e.diagonal_off_trace)
    e.right_nontrivial (by linarith [e.left_nontrivial])

end DiagonalSplit
namespace IsSubpolygon
variable (e : IsSubpolygon F P a b)
include e
lemma edge_eq (h : i ∈ Ico a b) : edge P i = edge F i := by
  unfold edge; rw [e.2 h.1 h.2.le, e.2 (show a ≤ i+1 by linarith[h.1]) (by linarith [h.2] : i+1 ≤ b)]

lemma trace_eq (y : a+1 < b) (f : IsGenericPolygon P (b-a+1)) :
    trace P = openArc F a b ∪ segment ℝ (F a) (F b) := by
 apply le_antisymm
 · calc
     trace P = _ := f.trace_eq_iUnion a
     _ ≤ _ := iUnion₂_subset fun i h => by
       obtain ⟨l,r⟩:=h; rcases lt_or_eq_of_le (show i≤b by omega) with r|r
       · rw [e.edge_eq ⟨l, r⟩, edge, ← insert_endpoints_openSegment]
         rintro x (z|k|g)
         · change x=F i at z; subst x; refine match l.eq_or_lt with
            | Or.inl j => Or.inr (by rw[←j];exact left_mem_segment ..)
            | Or.inr h => Or.inl (Or.inr ⟨_,⟨h,r⟩,rfl⟩)
         · change x=F _ at k; subst x; rcases lt_or_eq_of_le (Int.add_one_le_of_lt r) with v|v
           · exact Or.inl (Or.inr ⟨_, ⟨(show a < i + 1 from by omega), v⟩, rfl⟩)
           rw [v]; exact Or.inr (right_mem_segment ..)
         exact Or.inl (Or.inl (mem_iUnion₂.mpr ⟨i, ⟨l, r⟩, g⟩))
       · subst i; rw [edge, e.closing_vertex (by linarith[y]), e.2 (by linarith[y]) (le_refl _), segment_symm]; exact subset_union_right
 · apply union_subset
   · apply union_subset (iUnion₂_subset fun i h => subset_trans (openSegment_subset_segment ..) ?_)
       ?_
     · rintro _ ⟨i, ⟨l, r⟩, rfl⟩; rw [←e.2 l.le r.le]; exact vertex_mem_trace _
     change edge F _ ⊆ _; rw [← e.edge_eq h]; exact edge_subset_trace i
   rw [segment_symm, ← e.closing_vertex (by linarith[y]), ← e.2 (by linarith[y] : a ≤ b) (le_refl b)]; exact edge_subset_trace b
-- Swap via shifting `IsSubpolygon`.
end IsSubpolygon
end
open Set Function Filter _root_.Topology

variable {n i j a b : ℤ} {F P Q : VertexSequence}
namespace DiagonalSplit
variable (e : DiagonalSplit F n P Q a b)
include e
lemma trace_left : trace P = openArc F a b∪segment ℝ (F a) (F b) :=
  e.left_subpolygon.trace_eq e.left_nontrivial e.generic_left

lemma trace_right : trace Q = openArc F b (a+n)∪segment ℝ (F a) (F b) := by
  rw [e.right_subpolygon.trace_eq e.right_nontrivial e.generic_right, e.generic.periodic a,
      segment_symm]

lemma trace_subset_union : trace F ⊆ trace P∪trace Q := by
 rw [e.generic.trace_eq_iUnion a]; refine iUnion₂_subset fun i h => ?_
 rcases lt_or_ge i b with l|l
 · exact ((e.left_subpolygon.edge_eq ⟨h.1, l⟩).symm ▸ (edge_subset_trace (F := P) i)).trans
     subset_union_left
 exact ((e.right_subpolygon.edge_eq ⟨l, h.2⟩).symm ▸ (edge_subset_trace (F := Q) i)).trans
   subset_union_right

lemma disjoint_arcs : Disjoint (openArc F a b) (openArc F b (a+n)) := by
 have f := e.generic
 have N {x y : ℤ}(i : x ∈ Ico a b)(l : y ∈ Ico b (a+n)) : F x ≠ F y :=
   f.distinct_vertices _ _ (i.2.trans_le l.1) (by linarith[l.2, i.1])
 apply Set.disjoint_left.mpr
 rintro x (p|⟨i,h,rfl⟩) (q|⟨j,k,t⟩)
 · obtain ⟨i, h, m⟩ := mem_iUnion₂.mp p; obtain ⟨j, k, n⟩ := mem_iUnion₂.mp q
   exact disjoint_left.mp (f.disjoint_edges (N h k)) m n
 · obtain ⟨i, h, m⟩ := mem_iUnion₂.mp p
   exact f.vertex_notMem_openEdge j i (t ▸ m)
 · obtain ⟨j, h, m⟩ := mem_iUnion₂.mp q
   exact f.vertex_notMem_openEdge i j m
 · exact N (Ioo_subset_Ico_self h) (Ioo_subset_Ico_self k) t.symm

omit e in
private lemma arc_disjoint_diagonal (f : IsGenericPolygon F n) (g : DiagonalIn F a b (trace F)ᶜ)
    (_r : a < b) (i : b < a + n) :
    Disjoint (openArc F a b) (segment ℝ (F a) (F b)) := by
  refine disjoint_left.mpr fun x u h => ?_
  rw [← insert_endpoints_openSegment] at h
  rcases h with k|k|k
  · rcases u with m|⟨j,w,t⟩
    · obtain ⟨j, p, l⟩ := mem_iUnion₂.mp m; exact f.vertex_notMem_openEdge a j (k ▸ l)
    exact f.distinct_vertices a j w.1 (w.2.trans i) ((t.trans k).symm)
  · rcases u with m|⟨j,w,t⟩
    · obtain ⟨j, p, l⟩ := mem_iUnion₂.mp m; exact f.vertex_notMem_openEdge b j (k ▸ l)
    exact f.distinct_vertices j b w.2 (by linarith[w.1]) (t.trans k)
  · exact g k (openArc.subset_trace u)

lemma trace_disjoint_right : Disjoint (trace P) (openArc F b (a+n)) := by
 rw [e.trace_left]; apply disjoint_union_left.mpr; refine ⟨e.disjoint_arcs, ?_⟩
 have v := arc_disjoint_diagonal e.generic (show DiagonalIn F b (a+n) _ from by unfold DiagonalIn; rw[e.generic.periodic a, openSegment_symm]; exact e.diagonal_off_trace) (by linarith[e.right_nontrivial]) (by linarith[e.left_nontrivial]); rw [e.generic.periodic a, segment_symm] at v; exact v.symm

lemma trace_disjoint_left : Disjoint (trace Q) (openArc F a b) := by
 rw [e.trace_right]; exact disjoint_union_left.mpr ⟨e.disjoint_arcs.symm, (arc_disjoint_diagonal e.generic e.diagonal_off_trace (by linarith[e.left_nontrivial]) (by linarith[e.right_nontrivial])).symm⟩

end DiagonalSplit

end

end OAI.Topology.Schoenflies.EarDecomposition

namespace OAI.Topology.Schoenflies.EarDecomposition

open Set Function Filter _root_.Topology Metric Module
noncomputable section
section
variable {n i j l m k a b : ℤ} {F G P Q : VertexSequence}

lemma IsGenericPolygon.dense_compl (e : IsGenericPolygon F n) : Dense (trace F)ᶜ := by
 apply dense_compl_of_dimH_lt_finrank
 rw [trace, dimH_iUnion]; simp only [edge, Real.dimH_segment (e.adjacent_ne _)]
 simp [Complex.finrank_real_complex]

lemma dense_compl_traces (p : IsGenericPolygon F n) (q : IsGenericPolygon G m)
    (r : IsGenericPolygon Q l) :
    Dense ((trace F)ᶜ ∩ (trace G)ᶜ ∩ (trace Q)ᶜ) :=
  (p.dense_compl.inter_of_isOpen_right q.dense_compl
      q.isCompact_trace.isClosed.isOpen_compl).inter_of_isOpen_right r.dense_compl
    r.isCompact_trace.isClosed.isOpen_compl

variable {x y z : ℂ}

lemma cross_eq_zero (e : z ∈ segment ℝ x y) : cross (y-x) (z-x) = 0 := by
 obtain ⟨a, b, h, k, v, j⟩ := e
 rw [←j];simp[cross]; grind

lemma frequently_on_left {U : Set ℂ} (P : Dense U) (v : x ≠ y) (i : z ∈ segment ℝ x y) :
 ∃ᶠ w in 𝓝 z, 0 < cross (y-x) (w-x) ∧ w ∈ U := by
 let V := {w | 0 < cross (y-x) (w-x) }
 have c : IsOpen V := isOpen_lt continuous_const (by unfold cross; fun_prop)
 change ∃ᶠ w in 𝓝 z, w ∈ V ∩ U
 apply mem_closure_iff_frequently.mp
 apply closure_minimal (P.open_subset_closure_inter c) isClosed_closure
 let A := y-x
 let D (t : ℝ) := z+t • (Complex.I*A)
 have k : Tendsto D (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    have m : Continuous D := continuous_const.add (continuous_id.smul continuous_const)
    simpa [ContinuousWithinAt, D] using m.continuousWithinAt (x := (0 : ℝ)) (s := Ioi (0 : ℝ))
 refine mem_closure_of_tendsto k (Eventually.mono self_mem_nhdsWithin fun t (h : 0 < t) => ?_)
 have r : A ≠ 0 := sub_ne_zero.mpr v.symm; have N := Complex.normSq_pos.mpr r
 change 0 < cross A _
 rw [show cross A (D t-x) = cross A (z-x)+ t* Complex.normSq A from ?_, (cross_eq_zero i : cross A _ = 0)]; linarith[mul_pos h N]
 simp [cross, D, Complex.normSq_apply]; ring

variable {φ ψ ψ' : ℂ→ Parity}
-- Rim hypothesis along all edges.
abbrev HasLeftParity (F : VertexSequence) (s : ℂ→Parity) (p : Parity) :=
  ∀ i : ℤ, ∀ x ∈ openEdge F i, ∀ᶠ y in 𝓝 x, (0 < cross (F (i+1)-F i) (y-F i)→s y = p) ∧
    (cross (F (i+1)-F i) (y-F i) < 0→s y = p+1)

variable {shade : ℤ→VertexSequence→ℂ→Parity} (f : IsWindingParity shade)
include f
lemma parity_eq_of_preconnected {n F} (s : IsGenericPolygon F n) {A : Set ℂ} (i : IsPreconnected A)
    (e : A ⊆ (trace F)ᶜ) (p : x ∈ A) (q : y ∈ A) :
    shade n F x = shade n F y :=
  i.induction₂ (fun x y => shade n F x = shade n F y) (fun _x u => nhdsWithin_le_nhds
      (f.locally_constant s (e u) |>.symm)) (fun _ _ _ _ _ _ => Eq.trans)
    (fun _ _ _ _ => Eq.symm) p q

namespace DiagonalSplit

variable (e : DiagonalSplit F n P Q a b) {p q r : Parity}
include e
omit f in
lemma notMem_right_trace (l : x ∈ openEdge F i) (u : i ≥ a) (w : i < b) : x ∉ trace Q :=
  disjoint_right.mp e.trace_disjoint_left (Or.inl (mem_iUnion₂.mpr ⟨i, ⟨u, w⟩, l⟩))

omit f in
lemma notMem_left_trace (l : x ∈ openEdge F i) (u : i ≥ b) (w : i < a + n) : x ∉ trace P :=
  disjoint_right.mp e.trace_disjoint_right (Or.inl (mem_iUnion₂.mpr ⟨i, ⟨u, w⟩, l⟩))

theorem parity_left_edge (old : HasLeftParity F (shade n F) r)
    (left : HasLeftParity P (shade (b-a+1) P) p) (u : i ∈ Ico a b) (z : x ∈ openEdge F i) :
    r = p + shade (a+n-b+1) Q x := by
  obtain ⟨y, ⟨H, ⟨s, t⟩, w⟩, J, K, N⟩ :=
    (((frequently_on_left (dense_compl_traces e.generic e.generic_left e.generic_right)
            (e.generic.adjacent_ne i) ((openSegment_subset_segment ..) z)).and_eventually
          ((old i x z).and ((left i x (e.left_subpolygon.openEdge_eq u.1 u.2 ▸ z)).and
            (f.locally_constant e.generic_right (e.notMem_right_trace z u.1 u.2))))).exists)
  replace K := K.1 (by rwa[e.left_subpolygon.2 u.1 u.2.le, e.left_subpolygon.2 (show a ≤ i+1 from by linarith[u.1]) (show i+1 ≤ b from by linarith[u.2])])
  dsimp only at N
  rw [← N, ← K, ← J.1 H]; exact f.split e.left_nontrivial e.right_nontrivial e.generic e.generic_left e.generic_right e.left_subpolygon e.right_subpolygon s t w

theorem parity_right_edge (old : HasLeftParity F (shade n F) r)
    (right : HasLeftParity Q (shade (a+n-b+1) Q) q) (u : i ∈ Ico b (a+n)) (z : x ∈ openEdge F i) :
    r = shade (b-a+1) P x + q := by
  obtain ⟨y, ⟨H, ⟨s, t⟩, w⟩, J, K, N⟩ :=
    (((frequently_on_left (dense_compl_traces e.generic e.generic_left e.generic_right)
            (e.generic.adjacent_ne i) ((openSegment_subset_segment ..) z)).and_eventually
          ((old i x z).and ((right i x (e.right_subpolygon.openEdge_eq u.1 u.2 ▸ z)).and
            (f.locally_constant e.generic_left (e.notMem_left_trace z u.1 u.2))))).exists)
  replace K := K.1 (by rwa[e.right_subpolygon.2 u.1 u.2.le, e.right_subpolygon.2 (show b ≤ i+1 from by linarith[u.1]) (show i+1 ≤ a+n from by linarith[u.2])])
  dsimp only at N
  rw [← N, ← K, ← J.1 H]; exact f.split e.left_nontrivial e.right_nontrivial e.generic e.generic_left e.generic_right e.left_subpolygon e.right_subpolygon s t w

lemma leftParity_eq (o : IsInteriorDiagonal (shade n F) F a b)
    (left : HasLeftParity P (shade (b-a+1) P) p) (right : HasLeftParity Q (shade (a+n-b+1) Q) q) :
    p = q := by
  let j : ℂ := AffineMap.lineMap (F b) (F a) (1/2 : ℝ)
  have d : j ∈ openSegment ℝ (F b) (F a) :=
    lineMap_mem_openSegment _ _ _ (show (1/2 : ℝ) ∈ Ioo 0 1 by norm_num)
  have D : j∈ openSegment ℝ (F a) (F b):= by rw [openSegment_symm]; exact d
  have r : P b = F b := e.left_subpolygon.2 (by linarith[e.left_nontrivial]) (le_refl _)
  have E : P (b+1) = F a := e.left_subpolygon.closing_vertex (by linarith[e.left_nontrivial]); have l : Q (a+n) = F a := (e.right_subpolygon.2 (by linarith[e.right_nontrivial]) (le_refl _)).trans (e.generic.periodic a); have t : Q (a+n+1) = F b := e.right_subpolygon.closing_vertex (by linarith[e.right_nontrivial])
  obtain ⟨y, ⟨h, ⟨s, v⟩, w⟩, u, X, Y⟩ := (((frequently_on_left (dense_compl_traces e.generic e.generic_left e.generic_right) (e.generic.distinct_vertices a b (by linarith[e.left_nontrivial]) (by linarith[e.right_nontrivial]) |>.symm) (openSegment_subset_segment _ _ _ d)).and_eventually ((f.locally_constant e.generic (e.diagonal_off_trace D)).and ((left b j (by rw [openEdge, r, E]; exact d)).and (right (a+n) j (by rw[openEdge, l, t]; exact D))))).exists)
  replace X := X.1 (by rwa [r, E]); replace Y := Y.2 (show cross (Q _-Q _) _ < 0 from ?_)
  · obtain ⟨_, V⟩ := o D
    have U' :=
      f.split e.left_nontrivial e.right_nontrivial e.generic e.generic_left e.generic_right
        e.left_subpolygon e.right_subpolygon s v w
    rw [u, V, X, Y] at U'; revert U'; revert p q;intro p q
    grind
  rw [t, l]; specialize h; rw [IsGenericPolygon.cross_swap_base]; linarith

lemma parity_left_arc (o : HasLeftParity F (shade n F) r)
    (left : HasLeftParity P (shade (b-a+1) P) p) (u : x ∈ openArc F a b) :
    r = p+shade (a+n-b+1) Q x := by
 rcases u with h | ⟨j,h,rfl⟩
 · obtain ⟨i, h, m⟩ := mem_iUnion₂.mp h
   exact (e.parity_left_edge f o left h m)
 let l :=
   f.locally_constant e.generic_right (Set.disjoint_right.mp e.trace_disjoint_left
       (show F j ∈ openArc F a b from .inr ⟨j, h, rfl⟩))
 obtain ⟨v, w, g⟩ :=
   ((mem_closure_iff_frequently.mp (segment_subset_closure_openSegment
           (left_mem_segment ℝ (F j) (F (j+1))))).and_eventually l).exists
 change v ∈ openEdge F j at w; change shade _ _ _ = shade _ _ _ at g
 rw [← g]; exact (e.parity_left_edge f o left ⟨h.1.le, h.2⟩ w)

lemma parity_right_arc (o : HasLeftParity F (shade n F) r)
    (left : HasLeftParity Q (shade (a+n-b+1) Q) p) (u : x ∈ openArc F b (a+n)) :
    r = shade (b-a+1) P x+p := by
 rcases u with h | ⟨j,h,rfl⟩
 · obtain ⟨i, h, m⟩ := mem_iUnion₂.mp h
   exact (e.parity_right_edge f o left h m)
 let l :=
   f.locally_constant e.generic_left (Set.disjoint_right.mp e.trace_disjoint_right
       (show F j ∈ openArc F b (a+n) from .inr ⟨j, h, rfl⟩))
 obtain ⟨v, w, g⟩ :=
   ((mem_closure_iff_frequently.mp (segment_subset_closure_openSegment
           (left_mem_segment ℝ (F j) (F (j+1))))).and_eventually l).exists
 change v ∈ openEdge F j at w; change shade _ _ _ = shade _ _ _ at g
 rw [← g]; exact (e.parity_right_edge f o left ⟨h.1.le, h.2⟩ w)

end DiagonalSplit

lemma parity_zero_of_supporting_line (f' : IsGenericPolygon F n) (l : ℂ→L[ℝ]ℝ)
    (h : ∀ i, l (F i) ≤ l x) (g : l z < l x) (p : x ∉ trace F) :
    shade n F x = 0 := by
 let D := fun t : ℝ => x+t • (x-z)
 have d : Tendsto D (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have m : Continuous D := continuous_const.add (continuous_id.smul continuous_const)
    simpa [ContinuousWithinAt, D] using m.continuousWithinAt (x := (0 : ℝ)) (s := Ioi (0 : ℝ))
 obtain ⟨t, w, e⟩ :=
   (d.eventually (f.locally_constant f' p) |>.and (self_mem_nhdsWithin (a := (0 : ℝ))
         (s := Ioi (0 : ℝ)))).exists
 refine (Eq.symm (show shade n F (D t) = shade n F x from w)).trans
   (f.zero_of_separated f' ⟨l, fun i => ?_⟩)
 apply lt_of_le_of_lt (h i); simp only [D, _root_.map_add, map_smul, map_sub, smul_eq_mul]; exact lt_add_of_pos_right _ (mul_pos e (sub_pos.mpr g))

namespace DiagonalSplit
variable (e : DiagonalSplit F n P Q a b) {p q r : Parity}
include e
omit f in
lemma exists_separating_functional : ∃ l : ℂ→L[ℝ]ℝ, l (F a) = l (F b) ∧ l (F a) < l (F (a+1)) := by
 let A := F b-F a; let L : ℂ→L[ℝ]ℝ := A.re • Complex.imCLM-A.im • Complex.reCLM
 have h (x y:ℂ): L x-L y= cross (F b-F a) (x-y):=by rw [← map_sub]; rfl
 have k : L (F a) = L (F b) := Eq.symm (sub_eq_zero.mp (by rw[h]; unfold cross; ring))
 rcases lt_trichotomy (L (F a)) (L (F (a+1))) with j|j|j
 · exact ⟨_, k, j⟩
 · apply False.elim
   apply e.generic.noncollinear a (a+1) b (by omega) e.left_nontrivial (by linarith[e.right_nontrivial]); rw [IsGenericPolygon.cross_swap_vectors, ← h]; simp [j]
 exact ⟨-L, neg_inj.mpr k, neg_lt_neg j⟩

lemma leftParity_preserved (o : IsInteriorDiagonal (shade n F) F a b)
    (old : HasLeftParity F (shade n F) r) (left : HasLeftParity P (shade (b-a+1) P) p)
    (right : HasLeftParity Q (shade (a+n-b+1) Q) q) :
    r = p ∧ r = q := by
  have h := e.leftParity_eq f o left right; simp only [← h, and_self] at right ⊢
  obtain ⟨Z, A, B⟩ := e.exists_separating_functional; let U := Finset.Ico a (a+n)
  have t := e.left_nontrivial; have u := e.right_nontrivial
  obtain ⟨i, k, T⟩ :=
    U.exists_max_image (fun x => Z (F x)) ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have C : ∀ j : ℤ, Z (F j) ≤ Z (F i) := by
    intro j; obtain ⟨p, l⟩ := e.generic.exists_shift a j
    rw [← e.generic.periodic.zsmul p j]; exact T _ (Finset.mem_Ico.mpr l)
  have D : Z (F a) < Z (F i) := B.trans_le (C _)
  have di : a < i :=
    lt_of_le_of_ne (Finset.mem_Ico.mp k).1 (fun x => D.ne (congrArg (fun i => Z (F i)) x))
  have dj : i < a + n := (Finset.mem_Ico.mp k).2
  have v : i ≠ b := fun h => D.ne (by rwa[h] )
  rcases lt_or_gt_of_ne v with l|l
  · let Z0 : F i ∈ openArc F a b := Or.inr ⟨i, ⟨di, l⟩, rfl⟩
    have s := parity_left_arc f e old left Z0
    have s' : shade (a+n-b+1) Q (F i) = 0 := parity_zero_of_supporting_line f e.generic_right Z (fun j => by obtain ⟨v, p, h⟩ := e.right_subpolygon.vertex_in_interval u j; rw [h]; exact C v ) D (disjoint_right.mp e.trace_disjoint_left Z0)
    rwa [s', add_zero] at s
  let Z0 : F i ∈ openArc F b (a+n) := Or.inr ⟨i, ⟨l, dj⟩, rfl⟩
  have s := parity_right_arc f e old right Z0
  rw [parity_zero_of_supporting_line f e.generic_left Z _ D (disjoint_right.mp e.trace_disjoint_right Z0), zero_add] at s; exact s
  intro j; obtain ⟨v, p, h⟩ := e.left_subpolygon.vertex_in_interval t j; rw [h]; exact C v

theorem parity_right_zero (o : IsInteriorDiagonal (shade n F) F a b) (u : x ∈ openArc F a b) :
    shade (a+n-b+1) Q x = 0 := by
 obtain ⟨r, v⟩ := f.edge_jump _ _ e.generic; obtain ⟨p, w⟩ := f.edge_jump _ _ e.generic_left; obtain ⟨q, y⟩ := f.edge_jump _ _ e.generic_right
 have h := parity_left_arc f e v w u; have H := (e.leftParity_preserved f o v w y).1; exact add_eq_left.mp (h.symm.trans H)

theorem parity_left_zero (o : IsInteriorDiagonal (shade n F) F a b) (u : x ∈ openArc F b (a+n)) :
    shade (b-a+1) P x = 0 := by
 obtain ⟨r, v⟩ := f.edge_jump _ _ e.generic; obtain ⟨p, w⟩ := f.edge_jump _ _ e.generic_left; obtain ⟨q, y⟩ := f.edge_jump _ _ e.generic_right
 have h := parity_right_arc f e v y u; have H := (e.leftParity_preserved f o v w y).2; exact add_eq_right.mp (h.symm.trans H)

theorem off_other_traces (o : IsInteriorDiagonal (shade n F) F a b) (g : x ∉ trace P)
    (u : shade (b-a+1) P x = 1) :
    x ∉ trace Q ∧ x ∉ trace F := by
  have i : x ∉ trace Q := by
    rw [e.trace_right]; rintro (v|m)
    · exact zero_ne_one ((e.parity_left_zero f o v).symm.trans u)
    exact g (e.trace_left.symm ▸ (show x ∈ openArc F a b ∪ _ from Or.inr m))
  exact ⟨i, fun h => g ((e.trace_subset_union h).resolve_right i)⟩

end DiagonalSplit
end
open Set Function Filter _root_.Topology Metric
noncomputable section

variable {n i j l m k a b : ℤ} {F P Q : VertexSequence}
variable {shade : ℤ→VertexSequence→ℂ→Parity} (f : IsWindingParity shade)
namespace DiagonalSplit
variable (e : DiagonalSplit F n P Q a b)
include e f
lemma lift_diagonal (o : IsInteriorDiagonal (shade n F) F a b) {i j : ℤ} (u : a ≤ i) (l : i+1 < j)
    (w : j ≤ b) (t : i ≠ a ∨ j ≠ b)
    (h : IsInteriorDiagonal (shade (b-a+1) P) P i j) : IsInteriorDiagonal (shade n F) F i j := by
 change openSegment ℝ (F i) (F j) ⊆ _
 let T := openSegment ℝ (F i) (F j)
 have S (x : ℂ)(r : x ∈ T) : x ∉ trace P ∧ shade (b-a+1) P x = 1 := by
    refine h ?_; rw [e.left_subpolygon.2 u (show i ≤ b by omega), e.left_subpolygon.2 (show a ≤ j by omega) w]; exact r
 have R (x : ℂ)(r:x∈T): x∉ trace Q ∧ x∉trace F:= by exact e.off_other_traces f o (S x r).1 (S x r).2
 have M : IsPreconnected T:= by exact (convex_openSegment _ _ (𝕜:=ℝ)).isPreconnected
 intro x k
 refine And.intro (R _ k).2 ?_
 rw [f.split e.left_nontrivial e.right_nontrivial e.generic e.generic_left e.generic_right
     e.left_subpolygon e.right_subpolygon (R _ k).2 (S _ k).1 (R _ k).1, (S _ k).2]
 suffices E:shade (a+n-b+1) Q x=0 by rw [E,add_zero]
 have U {v} (h : F v ∈ closure T)(u : a < v)(w : v < b) : shade (a+n-b+1) Q x = 0 := by
    have m : F v ∈ openArc F a b := Or.inr ⟨v, ⟨u, w⟩, rfl⟩
    obtain ⟨y, Y, Z⟩ :=
      ((mem_closure_iff_frequently.mp h).and_eventually (f.locally_constant e.generic_right
            (disjoint_right.mp e.trace_disjoint_left m))).exists
    exact (parity_eq_of_preconnected f e.generic_right M (fun x i => (R x i).1) k Y).trans
      (Z.trans (e.parity_right_zero f o m))
 rcases t with t|t
 · exact U (segment_subset_closure_openSegment (left_mem_segment ..)) (by omega) (by omega)
 exact U (segment_subset_closure_openSegment (right_mem_segment ..)) (by omega) (by omega)

end DiagonalSplit

end

end

end OAI.Topology.Schoenflies.EarDecomposition

namespace OAI.Topology.Schoenflies.EarDecomposition

open Set Function Filter
open scoped _root_.Topology
noncomputable section

variable {n i j l m k a b : ℤ} {F P Q : VertexSequence} {shade : ℤ→VertexSequence→ℂ→Parity}

private lemma normalize_diagonal {φ : ℂ→ Parity} (f : IsGenericPolygon F n)
    (p : IsInteriorDiagonal φ F i j) (r : i+1 < j) (t : j+1 < i + n) (a : ℤ) :
    ∃ k l : ℤ, a ≤ k ∧ l < a + n ∧ k+1 < l ∧ l+1 < k + n ∧ IsInteriorDiagonal φ F k l := by
  obtain ⟨z, ⟨A, I⟩, -⟩ := existsUnique_add_zsmul_mem_Ico f.length_pos i a
  let k := i + z • n; let l := j+z•n
  change a ≤ k at A; change k < a + n at I
  have u:k+1<l:= by unfold k l; omega
  have v:l+1< k + n:= by unfold k l; omega
  have g:IsInteriorDiagonal φ F k l:=by unfold k l IsInteriorDiagonal DiagonalIn; rw [f.periodic.zsmul,f.periodic.zsmul]; exact p
  rcases lt_or_ge l (a+n) with s|s
  · exact ⟨k, l, A, s, u, v, g⟩
  refine ⟨l-n, k, by omega, I, by omega, by omega, ?_⟩
  unfold IsInteriorDiagonal DiagonalIn; rw [f.periodic.sub_eq l, openSegment_symm]; exact g

namespace DiagonalSplit
variable (f : IsWindingParity shade) (e : DiagonalSplit F n P Q a b)
include e f

lemma exists_shorter_diagonal (h : IsInteriorDiagonal (shade n F) F a b) (o : HasInteriorDiagonals)
    (l : 4 ≤ b-a+1) :
    ∃ i j : ℤ, i+1 < j ∧ j+1 < i + n ∧ j-i < b-a ∧ IsInteriorDiagonal (shade n F) F i j := by
  obtain ⟨i, j, c, d, q⟩ := o shade f e.generic_left l
  obtain ⟨i, j, A, B, C, D, x⟩ := normalize_diagonal e.generic_left q c d a
  have l:j≤b:=by omega
  have U := e.right_nontrivial
  refine ⟨i, j, C, by omega, by omega, e.lift_diagonal f h A C l (by omega) x⟩

end DiagonalSplit

lemma exists_ear_diagonal (f : IsWindingParity shade) (F' : IsGenericPolygon F n) (w : 4 ≤ n)
    (e : HasInteriorDiagonals) :
    ∃ i : ℤ, IsInteriorDiagonal (shade n F) F i (i+2) := by
 classical
 let T (k : ℕ) : Prop :=
   ∃ i j : ℤ, i+1 < j ∧ j+1 < i + n ∧ j-i = k ∧ IsInteriorDiagonal (shade n F) F i j
 have H : ∃ k,T k := by obtain ⟨a,b,h,k,l⟩:=e shade f F' w; exact ⟨(b-a).toNat,a,b,h,k,by omega,l⟩
 obtain ⟨i, j, l, t, L, R⟩ := Nat.find_spec H
 by_contra! h
 have P:j-i>2:= by have k : i+2≠j:= fun p=> h i (p ▸ R); omega
 let G : DiagonalSplit F n (subpolygon F i j) (subpolygon F j (i+n)) i j := { left_nontrivial := l, right_nontrivial := t, diagonal_off_trace := fun x h => (R h).1, generic := F', left_subpolygon := isSubpolygon_subpolygon l, right_subpolygon := isSubpolygon_subpolygon t }
 obtain ⟨c, d, C, D, K, E⟩ := G.exists_shorter_diagonal f R e (by omega)
 exact Nat.find_min H (m := (d-c).toNat) (by omega) (show T (d-c).toNat from ⟨c, d, C,
       D, by omega, E⟩)

def TriangleParity : Prop :=
  ∀ shade, IsWindingParity shade→ ∀ ⦃F : VertexSequence⦄, IsGenericPolygon F 3 → ∀ (i : ℤ)(x : ℂ),
    x ∈ convexHull ℝ ({F i, F (i+1), F (i+2)} : Set ℂ) → x ∉ trace F → shade 3 F x = 1

def IsEarTriangle (F : VertexSequence) (n i : ℤ) : Prop := let T := convexHull ℝ ({F i, F (i+1), F (i+2)} : Set ℂ); Disjoint (openArc F (i+2) (i+n)) T

lemma exists_earTriangle (E : HasWindingParity) (T : HasInteriorDiagonals) (t : TriangleParity)
    (F : IsGenericPolygon P n) (u : 4 ≤ n) :
    ∃ k, IsEarTriangle P n k := by
 obtain ⟨shade, v⟩ := E
 obtain ⟨i, R⟩ := exists_ear_diagonal v F u T
 let e : DiagonalSplit P n (subpolygon P i (i+2)) (subpolygon P (i+2) (i+n)) i (i+2) := { left_nontrivial := by omega, right_nontrivial := by omega, generic := F, diagonal_off_trace := fun x h => (R h).1, left_subpolygon := isSubpolygon_subpolygon (by omega), right_subpolygon := isSubpolygon_subpolygon (by omega)}
 let Q := subpolygon P i (i+2)
 have h : i+2-i+1=3:=by omega
 refine ⟨i, Set.disjoint_left.mpr ?_⟩
 intro x a b
 have A := Set.disjoint_right.mp e.trace_disjoint_right a
 have H := e.parity_left_zero v R a
 have G : x∈ convexHull ℝ ({Q i,Q (i+1),Q (i+2)}:Set ℂ):=by change _∈ convexHull ℝ ({P i,P (i+1),P (i+2)}:Set ℂ) at b; unfold Q; rwa [e.left_subpolygon.2 (le_refl i) (by omega),e.left_subpolygon.2 (by omega) (by omega : i+1 ≤ i+2), e.left_subpolygon.2 (by omega) (le_refl (i+2))]
 rw [h] at H; exact zero_ne_one (H.symm.trans (t shade v (h ▸ e.generic_left) i x G A))

end

end OAI.Topology.Schoenflies.EarDecomposition

namespace OAI.Topology.Schoenflies.EarDecomposition

open Set Function Filter _root_.Topology
open scoped _root_.Topology
noncomputable section

variable {n : ℕ} {c : PeriodicPartition n} {f : PlaneCurve}

abbrev sample (c : PeriodicPartition n) (f : PlaneCurve) : VertexSequence := f ∘ c.knots

private lemma openEdge_eq_image (c : PeriodicPartition n) (h : IsPiecewiseLinear c f) (i : ℤ) :
    openEdge (sample c f) i = f '' Ioo (c.knots i) (c.knots (i+1)) := by
 ext x; constructor
 · rintro ⟨a, b, u, v, w, rfl⟩
   have V := c.knot_lt_succ i; refine ⟨a * c.knots i + b*c.knots (i+1), ?_, ?_⟩
   · rw [show a = 1-b by linarith]; constructor <;> nlinarith
   rw [← show 1 - b = a from by linarith, h.affine_on_interval i b ⟨v.le, (by linarith)⟩]
   rfl
 · rintro ⟨t, ⟨u, v⟩, rfl⟩; let r := c.fraction i t
   have R := c.point_fraction t i
   have q : r ∈ Ioo 0 1 :=
     ⟨div_pos (sub_pos.mpr u) (sub_pos.mpr (c.knot_lt_succ i)),
         (div_lt_one (sub_pos.mpr (c.knot_lt_succ i))).mpr (by linarith)⟩
   exact ⟨(1-r), r, sub_pos.mpr q.2, q.1, sub_add_cancel ..,
       (h.affine_on_interval i r (Ioo_subset_Icc_self q)).symm.trans (congrArg f R)⟩

lemma IsSimplePolygon.isGenericPolygon_sample {c : PeriodicPartition n}
    (u : Schoenflies.IsSimplePolygon c f) (w : 3 ≤ n) :
    IsGenericPolygon (sample c f) n where
 three_le:=by exact_mod_cast w
 periodic:=fun x=>by unfold sample Function.comp; rw [c.add_period,u.1.period]
 distinct_vertices i j u' v := u.1.injective_mod_period _ _ (c.strictMono u') ((c.add_period ..) ▸ c.strictMono v)
 noncollinear := u.2.2
 disjoint_openEdges i j k p := by
   rw [openEdge_eq_image c u.2.1, openEdge_eq_image c u.2.1]
   apply disjoint_left.mpr; rintro _ ⟨s, ⟨a, b⟩, rfl⟩ ⟨t, ⟨e, g⟩, h⟩
   have V := u.1.injective_mod_period s t (b.trans (lt_of_le_of_lt (c.strictMono.monotone (show i+1 ≤ j by omega)) e)) (g.trans (lt_of_le_of_lt (c.strictMono.monotone (show j+1 ≤ i + n by omega)) (by rw[c.add_period]; linarith)))
   exact V h.symm

lemma ear_of_diagonal (E : HasWindingParity) (T : HasInteriorDiagonals) (K : TriangleParity) :
    HasEarTheorem := by
 intro n c f w m
 obtain ⟨i, u⟩ :=
   exists_earTriangle E T K (IsSimplePolygon.isGenericPolygon_sample w (Nat.le_of_succ_le m))
     (by exact_mod_cast m)

 refine ⟨i+1, fun y v => ?_⟩
 have p := v.1; have q := v.2
 change c.knots _ < y at p; change y < c.knots _ at q
 rw [show i+1+1 = i+2 by omega] at p
 rw [show i+1-1+n = i+n by omega] at q
 refine fun e => (show _ from (Set.disjoint_left.mp u) (show f y ∈ openArc (sample c f) (i+2)
       (i+n) from ?_) ?_)
 · -- t projection strict end.
   obtain ⟨k, h, s⟩ := c.exists_interval y
   have A : i+2≤ k:= by have := c.strictMono.lt_iff_lt.mp (p.trans s); omega
   have B : k < i+n:= by exact c.strictMono.lt_iff_lt.mp (lt_of_le_of_lt h q)
   rcases h.eq_or_lt with h|h
   · subst y; exact Or.inr ⟨k, ⟨c.strictMono.lt_iff_lt.mp p, B⟩, rfl⟩
   exact Or.inl (mem_iUnion₂.mpr ⟨k, ⟨A, B⟩, openEdge_eq_image c w.2.1 k ▸ mem_image_of_mem f
         ⟨h, s⟩⟩)
 unfold earTriangle at e
 rw [show i+1-1 = i by omega, show i+1+1 = i+2 by omega] at e; exact e

end

end OAI.Topology.Schoenflies.EarDecomposition

namespace OAI.Topology.Schoenflies

open Set Function Filter _root_.Topology
open scoped _root_.Topology
noncomputable section

lemma exists_ear : HasEarTheorem := by
 apply EarDecomposition.ear_of_diagonal WindingNumber.exists_windingParity
   EarDecomposition.hasInteriorDiagonals
 intros a b c d i x y z; exact EarDecomposition.triangle_parity d b y z

end

end OAI.Topology.Schoenflies

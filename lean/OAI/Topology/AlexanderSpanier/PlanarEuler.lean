import OAI.Topology.AlexanderSpanier.MayerVietoris

/-!
Euler estimates for compact planar regions compare their zeroth Betti numbers with those of their
frontiers.
-/

namespace OAI.Topology.AlexanderSpanier

noncomputable section

open Function Set _root_.Topology TopologicalSpace Filter
open Module (finrank)
open scoped Classical

open Metric

variable {X : Type} [TopologicalSpace X]

structure RegularRegion (K : Set X) : Prop where
 compact : IsCompact K
 closure_interior : closure (interior K) = K
 finiteBelow_frontier : FiniteBelow (frontier K) 2

abbrev HasCohomologyBelowTwo (K : Set X) := FiniteBelow K 2

namespace RegularRegion
variable [MetrizableSpace X]

lemma isCompact_frontier {K : Set X} (h : IsCompact K) : IsCompact (frontier K) :=
   h.of_isClosed_subset isClosed_frontier h.isClosed.frontier_subset

lemma of_disjoint_union {A B : Set X} (a : IsCompact A) (b : IsCompact B) (d : Disjoint A B)
   (w : RegularRegion (A∪B)) :
   RegularRegion A ∧ RegularRegion B ∧ χ (frontier (A∪B : Set X)) = χ (frontier A)+χ (frontier B) ∧
   b0 (frontier (A∪B)) = b0 (frontier A)+b0 (frontier B) := by

  have e : interior (A∪B) = interior A∪interior B :=
    interior_union_of_disjoint_closure (by rwa [a.isClosed.closure_eq, b.isClosed.closure_eq])
  have k : frontier (A∪B) = frontier A∪frontier B := by
    rw [(a.union b).isClosed.frontier_eq, a.isClosed.frontier_eq, b.isClosed.frontier_eq, e]
    grind [interior_subset]
  have t := w.closure_interior
  rw [e, closure_union] at t
  have A' := closure_minimal interior_subset a.isClosed
  have B' := closure_minimal interior_subset b.isClosed
  have h := w.finiteBelow_frontier
  rw [k] at h ⊢
  have g := d.mono a.isClosed.frontier_subset b.isClosed.frontier_subset
  obtain ⟨y, z⟩ :=
    finiteBelow_of_union (isCompact_frontier a) (isCompact_frontier b) h
      (finiteBelow_inter_of_disjoint g)
  exact ⟨⟨a, A'.antisymm (by
    intro x hx; exact ((t.symm ▸ Or.inl hx: x∈closure (interior A) ∪ closure (interior B))).resolve_right (fun e=>disjoint_left.mp d hx (B' e))),y⟩,⟨b,B'.antisymm (by
    intro x hx; exact ((t.symm ▸ Or.inr hx : x ∈ closure (interior A) ∪ closure (interior B))).resolve_left (fun e => disjoint_left.mp d (A' e) hx)), z⟩,
     (hasEuler_disjoint_union (isCompact_frontier a) (isCompact_frontier b) ⟨y.finiteCohomology, rfl⟩ ⟨z.finiteCohomology, rfl⟩ g).2,
      b0_disjoint (isCompact_frontier a) (isCompact_frontier b) h g⟩

end RegularRegion

namespace RegularRegion
variable {A : Set (ℝ × ℝ)} (x : ℝ × ℝ)

lemma exists_complement_in_ball (h : RegularRegion A) :
    ∃r, 0 < r ∧ ∃ E ⊆ closedBall x r, E ⊆ (interior A)ᶜ ∧ sphere x r ⊆ E ∧
      HasCohomologyBelowTwo A ∧ HasCohomologyBelowTwo E ∧ RegularRegion E ∧ χ (frontier E) =
        χ (frontier A) ∧ b0 (frontier E) = 1+b0 (frontier A) ∧
      χ A+χ E = 1+χ (frontier A) ∧ b0 A+b0 E = 1+b0 (frontier A) := by
 obtain ⟨r, j, t⟩ := h.compact.isBounded.subset_ball_lt 0 x
 let s := closedBall x r
 let E := s\interior A
 have a : IsClosed A := h.compact.isClosed
 have e : IsCompact E := (isCompact_closedBall ..).diff isOpen_interior
 have j' : A ⊆ s := t.trans ball_subset_closedBall
 have d : Disjoint (sphere x r) A := disjoint_left.mpr fun _ m q => ne_of_lt (t q) m
 have f : sphere x r ⊆ E :=
   fun _ y => ⟨sphere_subset_closedBall y, fun z => disjoint_left.mp d y (interior_subset z)⟩
 have u : A∪E=s:=by dsimp [E];grind [interior_subset]
 have i:A∩E=frontier A:=by rw [a.frontier_eq];dsimp [E];grind
 have ii : interior E = ball x r∩Aᶜ := by
    rw [show E = s∩(interior A)ᶜ from rfl, interior_inter, interior_compl, h.closure_interior]
    rw [show s = _ from rfl, interior_closedBall x j.ne']

 have m : closure (interior E) = E := by
    apply (closure_minimal interior_subset e.isClosed).antisymm
    rw [ii]
    rw [closure_inter_of_codisjoint_interior, closure_ball _ j.ne', closure_compl]
    · exact Subset.rfl
    rw [a.isOpen_compl.interior_eq, isOpen_ball.interior_eq, codisjoint_iff_le_sup]
    exact fun y _ => (em (y ∈ A)).imp (fun m => t m) id
 have border : frontier E = sphere x r∪frontier A := by
    rw [e.isClosed.frontier_eq, a.frontier_eq, ii]
    have m₁ : sphere x r=s\ball x r:=by ext; unfold s; simp only [sphere,mem_ofPred,Set.mem_sdiff,mem_closedBall,mem_ball]; grind
    rw [m₁]
    unfold E; grind [interior_subset]
 have sand : EulerBound s 1 1 :=
   EulerBound.convex (isCompact_closedBall ..) (convex_closedBall ..) ⟨_, mem_closedBall_self j.le⟩
 obtain ⟨y, z⟩ :=
   finiteBelow_of_union h.compact e (u.symm ▸ sand.finiteBelow.mono (show 1 ≤ 2 by omega))
     (i.symm ▸ h.finiteBelow_frontier)
 have island := hasEuler_planar_sphere x j
 have both :=
   island.disjoint_union ⟨isCompact_frontier h.compact, h.finiteBelow_frontier, rfl⟩
     (d.mono (by exact Subset.rfl) a.frontier_subset)

 refine ⟨r, j, E, sdiff_subset, fun _ m => m.2, f, y, z, ⟨e, m, border.symm ▸ both.finiteBelow⟩, ?_,
     ?_, ?_, ?_⟩
 · rw [border, both.euler_eq, zero_add]
 · rw [border, b0_disjoint island.compact (isCompact_frontier h.compact) both.finiteBelow
       (d.mono Set.Subset.rfl a.frontier_subset), b0_planar_sphere x j]
 · have v :=
     (hasEuler_union h.compact e ⟨y.finiteCohomology, rfl⟩ ⟨z.finiteCohomology, rfl⟩
         ⟨i.symm ▸ h.finiteBelow_frontier.finiteCohomology, rfl⟩).2
   rw [u, i, sand.euler_eq] at v
   omega
 have b : (b0 s : ℤ) = 1 := (euler_eq_betti_zero sand.finiteBelow).symm.trans sand.euler_eq
 rw [b0_add_of_finiteBelow h.compact e (u.symm ▸ sand.finiteBelow)
     (i.symm ▸ h.finiteBelow_frontier), i, u, (by exact_mod_cast b : b0 s = 1)]

lemma finiteBelow (h : RegularRegion A) : FiniteBelow A 2 := by
 obtain ⟨_, _, _, _, _, _, g, _⟩ := h.exists_complement_in_ball 0
 exact g

lemma lowerBound_of_nonempty (h : RegularRegion A) (t : A.Nonempty) :
   (b0 A : ℤ)+1-b0 (frontier A)+χ (frontier A) ≤ χ A := by
 have a : (interior A).Nonempty := by
    apply nonempty_iff_ne_empty.mpr;intro u
    have b := h.closure_interior; rw [u, closure_empty] at b; exact t.ne_empty b.symm
 obtain ⟨x₀, d⟩ := a
 obtain ⟨_, p, E, _, n, f, _, s, _, _, _, j, u⟩ := h.exists_complement_in_ball x₀
 have r := betti_one_pos_of_hole _ (fun z => n z d) p f s.finiteCohomology
 rw [euler_eq_betti_sub s] at j
 omega

lemma euler_lowerBound (h : RegularRegion A) :
    2*(b0 A : ℤ)-b0 (frontier A)+χ (frontier A) ≤ χ A := by
 refine induction_on_clopen (P := fun A => RegularRegion A→2*(b0 A : ℤ)-b0 (frontier A)+χ
     (frontier A) ≤ χ A)
    ?_ ?_ ?_ _ h.compact h.finiteBelow h
 · intro _
   rw [frontier_empty, b0_empty];simp
 · intro K _ _ y _ b l
   have := l.lowerBound_of_nonempty ⟨y.val, y.prop⟩
   omega
 intro V W v w j k d l r s
 obtain ⟨u, z, q, g⟩ := of_disjoint_union v w d s
 have a := l u
 have b := r z
 rw [g, q, b0_disjoint v w s.finiteBelow d,
    (hasEuler_disjoint_union v w ⟨j.finiteCohomology, rfl⟩ ⟨k.finiteCohomology, rfl⟩ d).2]
 omega

/-- Euler with boundary. -/
theorem eulerBound_of_frontier_eq_zero (h : RegularRegion A) (e : χ (frontier A) = 0) :
   EulerBound A 2 (2*(b0 A : ℤ)-b0 (frontier A)) := by
 refine ⟨h.compact, h.finiteBelow, ?_⟩
 obtain ⟨_, _, E, _, _, _, _, _, s, g, k, p, r⟩ := h.exists_complement_in_ball 0
 have a := h.euler_lowerBound
 have f := s.euler_lowerBound
 omega

lemma eq_of_eqOn_frontier {K : Set (ℝ × ℝ)} (e : IsCompact K) (f g : BoolMap K)
   (d : EqOn f.extend g.extend (frontier K)) :
    f = g := by
 let := isCompact_iff_compactSpace.mp e
 let U:= {p:K | f p≠g p}
 by_cases a : U=∅
 · exact ContinuousMap.ext fun x => not_not.mp (fun j => (a ▸ (show x ∈ U from j) : x ∈
         (∅:Set K)).elim)
 have t:IsClosed U:= (isClosed_discrete {p:Bool × Bool|p.1≠p.2}).preimage (f.continuous.prodMk g.continuous)
 let L := Subtype.val '' U
 have l : IsClosed L := (t.isCompact.image continuous_subtype_val).isClosed
 have i : L ⊆ interior K := by
    rintro _ ⟨x, n, rfl⟩;by_contra z
    have q := d (e.isClosed.frontier_eq.symm ▸ (show x.val ∈ K\interior K from ⟨x.prop, z⟩))
    rw [BoolMap.extend_apply _ x.prop, BoolMap.extend_apply _ x.prop] at q
    exact n q
 have o:IsOpen U:=(isOpen_discrete {p:Bool × Bool|p.1≠p.2}).preimage (f.continuous.prodMk g.continuous)

 obtain ⟨V, v, q⟩ := isOpen_induced_iff.mp o
 have p : IsOpen L := by
   convert isOpen_interior (s := K) |>.inter v
   ext x; exact ⟨fun z => ⟨i z, by obtain ⟨y, d, rfl⟩ := z;rwa [← q] at d⟩,
     fun z => ⟨⟨x, interior_subset z.1⟩, q ▸ z.2, rfl⟩⟩
 rcases isClopen_iff.mp ⟨l,p⟩ with h|h
 · exact False.elim (a (image_eq_empty.mp h))
 have u : IsCompact (univ : Set (ℝ × ℝ)) := h ▸ t.isCompact.image continuous_subtype_val
 exact (NoncompactSpace.noncompact_univ u).elim

end RegularRegion

end

end OAI.Topology.AlexanderSpanier

namespace OAI.Topology.AlexanderSpanier

open Function Set _root_.Topology TopologicalSpace Filter
open Module (finrank)
open scoped Classical
noncomputable section

namespace RegularRegion
variable {A E : Set (ℝ × ℝ)}

lemma euler_frontier_nonpos (h : RegularRegion A) : χ (frontier A) ≤ 0 := by
 obtain ⟨_, _, E, _, _, _, _, _, s, g, k, p, r⟩ := h.exists_complement_in_ball 0
 have a := h.euler_lowerBound
 have f := s.euler_lowerBound
 omega

lemma eulerBound_region (a : IsCompact A) (b : IsCompact E) (d : Disjoint A E)
    (h : RegularRegion (A∪E)) (v : χ (frontier (A∪E : Set (ℝ × ℝ))) = 0 ) :
    EulerBound A 2 (2*(b0 A : ℤ)-b0 (frontier A)) ∧ EulerBound (frontier A) 2 0 := by
 obtain ⟨AA, EE, r, u⟩ := of_disjoint_union a b d h
 have se := euler_frontier_nonpos AA; have ne := euler_frontier_nonpos EE
 have : χ (frontier A)=0 := by omega
 exact ⟨AA.eulerBound_of_frontier_eq_zero this, ⟨isCompact_frontier a, AA.finiteBelow_frontier,
       this⟩⟩

theorem frontier_union_inter (a : IsCompact A) (b : IsCompact E) (e : Disjoint A E) :
    frontier (A∪ E) ∩ A = frontier A := by
 have k : frontier (A∪E : Set (ℝ × ℝ)) = frontier A∪frontier E := by
    rw [(a.union b).isClosed.frontier_eq, a.isClosed.frontier_eq, b.isClosed.frontier_eq,
        interior_union_of_disjoint_closure (by rwa [a.isClosed.closure_eq,b.isClosed.closure_eq])]; grind [interior_subset]
 rw [k]; ext x; simp only [mem_inter_iff, mem_union]; exact ⟨fun ⟨h, j⟩ => h.resolve_right fun n => Set.disjoint_left.mp e j (b.isClosed.frontier_subset n),
    fun k => ⟨ Or.inl k, a.isClosed.frontier_subset k ⟩⟩

end RegularRegion
namespace PlanarChart
variable {X : Type} [TopologicalSpace X] [T2Space X]
variable {S T : Set X} {f : X → ℝ × ℝ} (k : IsCompact S) (h : IsCompact T)
    (u : T ⊆ S)(l : ContinuousOn f S) (r : InjOn f S) (p : RegularRegion (f '' S))(c :
        frontier (f '' S) = f '' T) (v : χ (frontier (f '' S)) = 0)

private def imageHomeomorph {W : Set X} (m : IsCompact W) (j : W ⊆ S) : W≃ₜ (f '' W) := by
 letI := isCompact_iff_compactSpace.mp m
 exact (((l.mono j).domRestrict).isClosedEmbedding (r.mono j).injective).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (by ext; simp [image]))

include l r in
omit [T2Space X] in
private lemma eulerBound_of_image {W : Set X} (m : IsCompact W) (j : W ⊆ S) {n i}
    (a : EulerBound (f '' W) n i) :
    EulerBound W n i :=
  ⟨m, finiteBelow_homeomorph (imageHomeomorph l r m j).symm a.finiteBelow,
 (hasEuler_homeomorph (imageHomeomorph l r m j).symm ⟨a.finiteBelow.finiteCohomology, a.euler_eq⟩).2⟩

include u l r p c v h

/-- χ formula applies on any compact piece separated from others. -/
lemma eulerBound_slice {A B : Set X} (s : S = A∪B) (a : IsCompact A) (b : IsCompact B)
    (e : Disjoint A B) :
 EulerBound A 2 (2*(b0 A : ℤ)-b0 (T∩A : Set X)) ∧ EulerBound (T∩A) 2 0 := by
   have y : A ⊆ S := (s ▸ subset_union_left)
   have z : B ⊆ S := (s ▸ subset_union_right)
   have i : IsCompact (f '' A) := a.image_of_continuousOn (l.mono y)
   have j := b.image_of_continuousOn (l.mono z)
   have w : Disjoint (f '' A) (f '' B) := by rw [Set.disjoint_left]; rintro w₁ ⟨x,g,G⟩ ⟨r',h,H⟩; exact Set.disjoint_left.mp e g ((r (y g) (z h) (G.trans H.symm)).symm ▸ h)
   have α : f '' S = f '' A ∪ f '' B := by rw [s,image_union]
   obtain ⟨t, x⟩ := RegularRegion.eulerBound_region i j w (α ▸ p) (α ▸ v)
   have βκ : frontier (f '' A) = f '' (T∩A) := by
      rw [← RegularRegion.frontier_union_inter i j w, ← α, c, image_inter_on (t := A) (s := T)
          (fun x w j z => r (y w) (u z))]
   have g := h.inter a
   rw [βκ] at t x
   have m := eulerBound_of_image l r a y t; change EulerBound A 2 _ at m
   refine ⟨?_, eulerBound_of_image l r g (inter_subset_right.trans y) x⟩
   convert m using 1; unfold b0
   rw [betti_homeomorph (imageHomeomorph l r a y), betti_homeomorph
       (imageHomeomorph l r g (inter_subset_right.trans y))]

end PlanarChart

end

end OAI.Topology.AlexanderSpanier

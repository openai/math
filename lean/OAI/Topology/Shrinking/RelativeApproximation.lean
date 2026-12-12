import OAI.Topology.Cell.Split
import OAI.Topology.Shrinking.NestedCharts

/-!
Enlarge the fixed graph in a comparison of projections by successively removing large fibers.
Refinement in both directions gives a homeomorphism approximating the comparison relation.
-/

namespace OAI.Topology.Shrinking

open Set Function _root_.Topology TopologicalSpace Filter Metric

noncomputable section

namespace Comparison

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    [CompactSpace X] [CompactSpace Y] [CompactSpace Z] {bX : Set X} {bY : Set Y} {bZ U : Set Z}
    {z : Z} (p : Comparison bX bY bZ) {n : ℕ} {N : Set (X×Y)}

omit [CompactSpace Z] in

/-- Enlarge the fixed region of a comparison using a nested chart. -/
theorem insert_chart (d : NestedChart bZ (multipleValues p.left.q) U z) (v : Cell.IsCell n univ bX)
    (w : Cell.IsCell n univ bZ)
    (u : Disjoint d.closedOuter (closure (multipleValues p.right.q)))
      (h : Disjoint d.closedOuter p.fixedSet)
    (e : p.graph ⊆ N) (t : (p.left.q ⁻¹' d.closedOuter) ×ˢ (p.right.q ⁻¹' d.closedOuter) ⊆ N) :
    ∃ b : Comparison bX bY bZ, b.fixedSet = p.fixedSet ∪ d.closedInner ∧ b.left = p.left ∧
      b.fixedGraph.Enlarges p.fixedGraph ∧ b.graph ⊆ N := by
  obtain ⟨j⟩ := d.exists_insertedProjection p.left p.right v w u (h.mono_right p.boundary_subset)
  have g : Disjoint d.closedInner p.fixedSet :=
    h.mono_left (subset_trans d.closedInner_subset d.outer_subset_closed)
  have free : Disjoint d.closedOuter (multipleValues p.right.q) := u.mono_right subset_closure
  let L := p.fixedSet ∪ d.closedInner
  have x (y : Y) (u : p.right.q y ∈ p.fixedSet) : j.projection.q y = p.right.q y :=
    j.unchanged y (fun i => disjoint_left.mp h (d.outer_subset_closed i) u)
  have H : p.right.q ⁻¹' p.fixedSet = j.projection.q ⁻¹' p.fixedSet := by
    ext y; change p.right.q y ∈ p.fixedSet ↔ j.projection.q y ∈ p.fixedSet; constructor <;> intro b
    · exact (x y b).symm ▸ (show p.right.q y ∈ p.fixedSet from b)
    exact j.unchanged y (fun i => disjoint_left.mp h (d.outer_subset_closed
          ((j.openOuter_iff y).mpr i)) b) ▸ b
  have narrow (x : Z) : d.compress x ∈ d.closedInner ↔ x ∈ d.closedInner := by
    constructor
    · intro b; rw [← d.embed.injective (d.fixes_inner _ b)]; exact b
    · intro b; rwa [d.fixes_inner x b]
  have F : j.i '' (p.left.q ⁻¹' d.closedInner) = j.projection.q ⁻¹' d.closedInner := by
    ext y; constructor
    · rintro ⟨u, h, rfl⟩
      rw [mem_preimage, j.commutes, narrow]; exact h
    intro b; obtain ⟨x, rfl⟩ := subset_of_eq j.range_eq.symm ((j.closedOuter_iff _).mp (d.outer_subset_closed (d.closedInner_subset b)))
    rw [mem_preimage, j.commutes, narrow] at b; exact mem_image_of_mem _ b
  let Z0 := CompactGraph.ofContinuousOn ((d.isClosed_inner.preimage p.left.cont).isCompact) j.i
    j.embed.continuous.continuousOn F j.embed.injective.injOn
  have f : p.fixedGraph.Agrees Z0 := by
    intro x y a b q v
    have B := Z0.mem_dom v; have o := Z0.mem_ran v
    apply iff_of_false
    · rintro rfl; exact disjoint_left.mp g B (p.fixedGraph.mem_dom q)
    rintro rfl; exact disjoint_left.mp g o (subset_of_eq H (p.fixedGraph.mem_ran q))
  let Q :=
    (p.fixedGraph.paste Z0 f).cast (preimage_union ..).symm (show _ = j.projection.q ⁻¹' L from
    (congrArg (· ∪ (j.projection.q ⁻¹' d.closedInner)) H).trans (preimage_union ..).symm)
  let k : Comparison bX bY bZ := {
    left := p.left
    right := j.projection
    fixedSet := L
    boundary_subset := p.boundary_subset.trans subset_union_left
    closed_fixedSet := p.closed_fixedSet.union d.isClosed_inner
    fixedGraph := Q
    commutes := ?o
    regular_left := ?l
    regular_right := ?r
    separate_left := ?i
    separate_right := ?j }
  refine ⟨k, ?_, ?_, ?_, ?_⟩
  case l =>
    apply disjoint_left.mpr; intro z m i
    rcases frontier_union_subset _ _ m with ⟨t,-⟩|⟨-,t⟩
    · exact disjoint_left.mp p.regular_left t i
    exact disjoint_left.mp d.inner_boundary_disjoint ⟨d.isClosed_inner.frontier_subset t,
      notMem_subset (d.isOpen_inner.subset_interior_iff.mpr d.inner_subset_closed) t.2⟩ i
  case r =>
    apply disjoint_left.mpr; intro z m i
    rcases frontier_union_subset _ _ m with ⟨t,-⟩|⟨-,t⟩
    · rcases j.multipleValues_subset i with t'|⟨x,e,q⟩
      · exact disjoint_left.mp p.regular_right t t'
      exact disjoint_left.mp h (q ▸ d.mem_closedOuter x) (p.closed_fixedSet.frontier_subset t)
    have l := d.isClosed_inner.frontier_subset t
    rcases j.multipleValues_subset i with t'|⟨x,e,q⟩
    · exact disjoint_left.mp free (d.outer_subset_closed (d.closedInner_subset l)) t'
    have b : x = z := d.embed.injective (q.trans (d.fixes_inner z l).symm)
    exact disjoint_left.mp d.inner_boundary_disjoint ⟨l, notMem_subset
        (d.isOpen_inner.subset_interior_iff.mpr d.inner_subset_closed) t.2⟩
      (b ▸ e)
  case i =>
    intro z m i o; have l := closure_mono j.multipleValues_subset o; rw [closure_union] at l
    rcases l with l|l; exact p.separate_left z (fun h => m (Or.inl h)) i l
    have g : z ∈ d.closedOuter :=
      closure_minimal (fun _ h => subset_of_eq d.range_eq (image_subset_range _ _ h))
      d.isClosed_outer l
    by_cases h : z ∈ d.openOuter
    · exact d.avoids_image_closure z ⟨h, fun t => m (Or.inr t)⟩ i l
    exact disjoint_left.mp d.outer_boundary_disjoint ⟨g, h⟩ i
  case j =>
    intro z m i
    rcases j.multipleValues_subset i with t|⟨x,t,e⟩
    · exact p.separate_right z (fun h => m (Or.inl h)) t
    refine d.image_avoids_closure z ⟨?_, fun t => m (Or.inr t)⟩ ⟨x, t, e⟩
    exact e ▸ ((d.mem_openOuter_iff x).mpr (fun h => disjoint_left.mp p.left.boundary_regular h t))
  case o =>
    rintro a b (f|k)
    · exact (p.commutes _ _ f).trans (x _ (p.fixedGraph.mem_ran f)).symm
    obtain ⟨t, rfl⟩ := CompactGraph.ofContinuousOn_rel.mp k
    rw [j.commutes, d.fixes_inner _ t]
  · rfl
  · rfl
  · exact p.fixedGraph.enlarges_left Z0 f
  rintro ⟨a, b⟩ H
  change (a, b) ∈ N
  rcases H with (w|w)|w
  · exact e (Or.inl w)
  · change Z0.rel a b at w
    obtain ⟨u, rfl⟩ := CompactGraph.ofContinuousOn_rel.mp w
    exact t ⟨d.outer_subset_closed (d.closedInner_subset u), subset_of_eq j.range_eq
        (mem_range_self _)⟩
  change p.left.q a ∉ L ∧ p.left.q a = j.projection.q b at w
  by_cases b' : p.right.q b ∈ d.closedOuter
  · exact t ⟨show p.left.q a ∈ d.closedOuter from w.2.symm ▸ ((j.closedOuter_iff b).mpr b'), b'⟩
  exact e (Or.inr ⟨fun t => w.1 (Or.inl t), w.2.trans (j.unchanged _
          (notMem_subset d.outer_subset_closed b'))⟩)

end Comparison

end

end OAI.Topology.Shrinking

namespace OAI.Topology.Shrinking

open Set Function _root_.Topology TopologicalSpace Filter Metric

noncomputable section
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
 [CompactSpace X] [CompactSpace Y] [CompactSpace Z] {A bX : Set X} {bY : Set Y}
 {bZ : Set Z} {n : ℕ}

namespace NestedChart

private def transport {u : X} {K : Set X} {S D : Set Y} (p : NestedChart bX A K u) (f : X ≃ₜ Y)
    (h : bX = f ⁻¹' bY) (e : f '' A = S) (k : f '' K ⊆ D) : NestedChart bY S D (f u) := by
  let g := ⇑f ∘ p.compress ∘ ⇑f.symm
  have H (x : X) : g (f x) = f (p.compress x) := by simp [g]
  have v : g '' S = f '' (p.compress '' A) := by
    rw [← e, image_image]; simp_rw [H]; rw [image_image]
  refine {
    closedOuter := f '' p.closedOuter
    openOuter := f '' p.openOuter
    closedInner := f '' p.closedInner
    openInner := f '' p.openInner
    isClosed_outer := f.isClosedMap _ p.isClosed_outer
    isOpen_outer := f.isOpenMap _ p.isOpen_outer
    isClosed_inner := f.isClosedMap _ p.isClosed_inner
    isOpen_inner := f.isOpenMap _ p.isOpen_inner
    outer_subset := (image_mono p.outer_subset).trans k
    inner_subset_closed := image_mono p.inner_subset_closed
    closedInner_subset := image_mono p.closedInner_subset
    outer_subset_closed := image_mono p.outer_subset_closed
    mem_inner := mem_image_of_mem _ p.mem_inner
    outer_boundary_disjoint := ?_
    inner_boundary_disjoint := ?_
    compress := g
    embed := f.isClosedEmbedding.comp (p.embed.comp f.symm.isClosedEmbedding)
    range_eq := ?_
    preimage_openOuter := ?_
    fixes_inner := ?_
    image_avoids_closure := ?_
    avoids_image_closure := ?_ }
  · exact e ▸ image_sdiff f.injective _ _ ▸ disjoint_image_of_injective f.injective
      p.outer_boundary_disjoint
  · exact e ▸ image_sdiff f.injective _ _ ▸ disjoint_image_of_injective f.injective
      p.inner_boundary_disjoint
  · rw [range_comp, range_comp, f.symm.surjective.range_eq, image_univ, p.range_eq]
  · ext x; obtain ⟨x, rfl⟩ := f.surjective x
    rw [mem_preimage, H, f.injective.mem_set_image, p.mem_openOuter_iff, h]; rfl
  · rintro _ ⟨x, h, rfl⟩; rw [H, p.fixes_inner x h]
  · intro y; obtain ⟨x, rfl⟩ := f.surjective y
    rw [v, ← e, ← Homeomorph.image_closure, ← image_sdiff f.injective]
    simpa using p.image_avoids_closure x
  intro y; obtain ⟨x, rfl⟩ := f.surjective y
  rw [v, ← e, ← Homeomorph.image_closure, ← image_sdiff f.injective]; simpa using p.avoids_image_closure x

omit [CompactSpace Z] in
theorem exists_of_cell (h : Cell.IsCell n univ bZ) {c : Z} {A U : Set Z}
    (o : U ∈ 𝓝 c) (f : U ⊆ bZᶜ) (k : A.Countable) (d : IsNowhereDense A) :
    Nonempty (NestedChart bZ A U c) := by
  let B := Cell.Ball (Cell.ModelSpace n)
  obtain ⟨p, s⟩ :=
    Cell.IsCell.exists_boundary_equiv (Cell.IsCell.ball (E := Cell.ModelSpace n) (n := n)
        (by simp [Cell.ModelSpace])) h
  let e : B ≃ₜ Z := ((Homeomorph.Set.univ _).symm.trans p.map).trans (Homeomorph.Set.univ _)
  have v : Cell.ballBoundary = e ⁻¹' bZ := by
    ext x; exact s (show p.rel x (e x) from p.rel_map ⟨x, mem_univ _⟩)
  have W : e ⁻¹' U ⊆ Cell.ballBoundaryᶜ := fun x g d => f g (subset_of_eq v d)
  obtain ⟨x, rfl⟩ := e.surjective c
  obtain ⟨t⟩ :=
    exists_nestedChart (A := e ⁻¹' A) (U := e ⁻¹' U) (e.continuous.continuousAt.preimage_mem_nhds o)
    W (k.preimage e.injective) (by rw [← Homeomorph.image_symm];
                                   exact e.symm.isEmbedding.toIsInducing.isNowhereDense_image d)
  exact ⟨t.transport e v (image_preimage_eq _ e.surjective) (image_preimage_subset _ _)⟩

end NestedChart

namespace Comparison
variable (p : Comparison bX bY bZ) (v : Cell.IsCell n univ bX) (w : Cell.IsCell n univ bZ)

omit [CompactSpace Z] in
private lemma fiber_product_nhds {x : Z} (t : x ∉ p.fixedSet) {N : Set (X × Y)} (o : IsOpen N)
    (h : p.graph ⊆ N) :
    ∃ U ∈ 𝓝 x, (p.left.q ⁻¹' U) ×ˢ (p.right.q ⁻¹' U) ⊆ N := by
  let f := Prod.map p.left.q p.right.q
  have c : IsClosed (f '' Nᶜ) := (o.isClosed_compl.isCompact.image
    (p.left.cont.prodMap p.right.cont)).isClosed
  have e : (x, x) ∈ (f '' Nᶜ)ᶜ := by
    rintro ⟨⟨a, b⟩, v, r⟩
    have d : p.left.q a = x := congrArg Prod.fst r
    exact v (h (Or.inr ⟨d ▸ t, d.trans (congrArg Prod.snd r.symm)⟩))
  obtain ⟨V, a, W, b, m⟩ := mem_nhds_prod_iff.mp (c.isOpen_compl.mem_nhds e)
  refine ⟨V ∩ W, inter_mem a b, fun z u => ?_⟩
  by_contra d; exact m (show f z ∈ V ×ˢ W from ⟨u.1.1, u.2.2⟩) (mem_image_of_mem f d)

include v w in
omit [CompactSpace Z] in
private theorem remove_value (N : Set (X × Y)) (o : IsOpen N) (u : p.graph ⊆ N) {x : Z}
    (z : x ∈ multipleValues p.left.q) : ∃ a : Comparison bX bY bZ, p.fixedSet ⊆ a.fixedSet ∧
      a.fixedGraph.Enlarges p.fixedGraph ∧
      a.left = p.left ∧ x ∈ a.fixedSet ∧ a.graph ⊆ N := by
  by_cases h : x ∈ p.fixedSet; exact ⟨p, Subset.rfl, Subset.rfl, rfl, h, u⟩
  obtain ⟨B, i, r⟩ := p.fiber_product_nhds h o u
  let U := (B ∩ p.fixedSetᶜ) ∩ (closure (multipleValues p.right.q))ᶜ
  obtain ⟨c⟩ :=
    NestedChart.exists_of_cell w (A := multipleValues p.left.q) (show U ∈ 𝓝 x from inter_mem
    (inter_mem i (p.closed_fixedSet.isOpen_compl.mem_nhds h))
    (isClosed_closure.isOpen_compl.mem_nhds (p.separate_left x h z)))
    (fun _ t => notMem_subset p.boundary_subset t.1.2) p.left.nullFibers.countable p.left.nowhereDense
  obtain ⟨b, E, f, s, k⟩ :=
    p.insert_chart (N := N) c v w (disjoint_left.mpr (fun x u => (c.outer_subset u).2))
    (disjoint_left.mpr (fun x u => (c.outer_subset u).1.2)) u (fun z h => r ⟨(c.outer_subset h.1).1.1, (c.outer_subset h.2).1.1⟩)
  exact ⟨b, E.symm ▸ subset_union_left, s, f, E.symm ▸ Or.inr (c.inner_subset_closed c.mem_inner),
      k⟩

include v w in
omit [CompactSpace Z] in
private theorem remove_finset {N : Set (X × Y)} (o : IsOpen N) (u : p.graph ⊆ N) (S : Finset Z) :
    (↑S : Set Z) ⊆ multipleValues p.left.q → ∃ a : Comparison bX bY bZ,
      a.fixedGraph.Enlarges p.fixedGraph ∧ a.left = p.left ∧
        (↑S : Set Z) ⊆ a.fixedSet ∧ a.graph ⊆ N := by
  classical
  induction S using Finset.induction with
  | empty => intro; exact ⟨p,Subset.rfl,rfl,by simp,u⟩
  | insert c s h e =>
    intro b
    obtain ⟨k, K, d, m, i⟩ := e (fun _ h => b (Finset.mem_insert_of_mem h))
    obtain ⟨a, j, l, g, z, t⟩ :=
      k.remove_value v w N o i (show c ∈ _ from d.symm ▸ b (Finset.mem_insert_self ..))
    refine ⟨a, l.trans K, g.trans d, fun x t => ?_, t⟩
    rcases Finset.mem_insert.mp t with rfl|u; exact z
    exact j (m u)

include v w in
omit [CompactSpace Z] in
private theorem refine_smallSlices (N : Set (X × Y)) (o : IsOpen N) (u : p.graph ⊆ N) {ε : ℝ}
    (g : 0 < ε) :
    ∃ a : Comparison bX bY bZ, a.fixedGraph.Enlarges p.fixedGraph ∧ a.graph ⊆ N ∧
      HasSmallSlices a.graph ε := by
  let k := p.left.nullFibers ε g
  obtain ⟨q, j, E, h, t⟩ :=
    p.remove_finset v w o u k.toFinset (fun x t => largeFibers_subset g (k.mem_toFinset.mp t))
  refine ⟨q, j, t, fun x y z => q.smallSlices ?_ g x y z⟩
  rw [E]; exact fun x t => h (k.mem_toFinset.mpr t)

omit [CompactSpace Z] in

theorem approximate_by_homeo (b : Cell.IsCell n univ bY) {V : Set (X × Y)} (o : IsOpen V)
    (u : p.graph ⊆ V)

    (v : Cell.IsCell n univ bX) (w : Cell.IsCell n univ bZ) :
    ∃ t : CompactGraph (univ : Set X) (univ : Set Y), t.Enlarges p.fixedGraph ∧ t.graph ⊆ V := by
  let T := { z : Comparison bX bY bZ // z.fixedGraph.Enlarges p.fixedGraph }
  apply relation_limit (K := p.fixedGraph.graph) (R := fun z : T => z.val.graph)
    (s := ⟨p, Subset.rfl⟩)
    (fun i => i.val.graph_closed) (fun i x => i.val.exists_right x) (fun i y => i.val.exists_left y)
    (fun i x h => Or.inl (i.prop h)) o u
  · rintro ε h ⟨q, f⟩ N g k
    obtain ⟨r, s, t, u⟩ := q.refine_smallSlices v w N g k h; exact ⟨⟨r, s.trans f⟩, t, u⟩
  rintro ε h ⟨q, f⟩ N g k
  obtain ⟨r, s, t, u⟩ :=
    q.symm.refine_smallSlices b w (Prod.swap ⁻¹' N) (g.preimage continuous_swap)
    (fun ⟨y, x⟩ a => k (q.symm_rel.mp a)) h
  let Q : T := ⟨r.symm, (show r.symm.fixedGraph.Enlarges q.fixedGraph from fun ⟨x, y⟩ e =>
    s (show (y, x) ∈ q.symm.fixedGraph.graph from e)) |>.trans f⟩
  exact ⟨Q, fun ⟨x, y⟩ d => t (show (y, x) ∈ r.graph from r.symm_rel.mp d),
      fun x y z t v => u (r.symm_rel.mp t) (r.symm_rel.mp v)⟩

end Comparison

end

end OAI.Topology.Shrinking

import OAI.Topology.CellCollars

/-!
Split the boundary of a cell into two faces along their common boundary. A homeomorphism of one
face extends over the cell.
-/

namespace OAI.Topology

open Set Function _root_.Topology TopologicalSpace Metric
open scoped unitInterval

noncomputable section

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
 [T2Space X] [T2Space Y]
 {U A C E U' C' : Set X} {V B D F : Set Y} {S T L : Set Z} {n m : ℕ}

structure Cell.IsSplitCell (n : ℕ) (U A C E : Set X) : Prop where
  whole : Cell.IsCell (n+1) U (A ∪ C)
  face : Cell.IsCell n A E
  other : Cell.IsCell n C E
  seam : A ∩ C = E

namespace Cell.IsCell

omit [T2Space Y] in

theorem of_restriction {U' A' : Set X} {V' B' : Set Y} (q : CompactGraph U' V') (h : IsCell n U A')
    (a : U ⊆ U') (b : V ⊆ V') (e : B' ⊆ V) (s : q.Matches U V) (t : q.Matches A' B') :
    IsCell n V B' := transfer h e (q.restrict a b s h.compact.isClosed) (fun _ _ v => t v.1)

omit [T2Space X] [T2Space Y] in
/-- Cells of the same dimension admit a homeomorphism carrying boundary to boundary. -/
theorem exists_boundary_equiv (u : IsCell n U A) (v : IsCell n V B) :
    ∃ q : CompactGraph U V, q.Matches A B := by
  let p := u.2.choose
  let k := v.2.choose
  exact ⟨p.symm.trans k, p.symm.matches_trans k (p.matches_symm u.2.choose_spec) v.2.choose_spec⟩

omit [T2Space X] in

theorem point (a : X) : IsCell 0 ({a} : Set X) ∅ := by
  let Z := ModelSpace 0
  have i : IsCompact (unitBox (ModelSpace 0)) := isCompact_closedBall ..
  let p :=
    CompactGraph.ofContinuousOn (f := fun _ : ModelSpace 0 => a) i continuous_const.continuousOn
    (show (fun _ => a) '' unitBox (ModelSpace 0) = {a} from Set.Nonempty.image_const (by simp [unitBox]) a)
    (fun _ _ _ _ _ => Subsingleton.elim ..)
  refine ⟨empty_subset _, p, fun x y _ => iff_of_false (fun h => ?_) (notMem_empty _)⟩
  rw [show x = 0 from Subsingleton.elim ..] at h
  exact zero_ne_one ((norm_zero (E := ModelSpace 0)).symm.trans (mem_sphere_zero_iff_norm.mp h))

omit [T2Space X] in
omit [T2Space Y] in
theorem prod_singleton (a : IsCell n U A) (b : Y) : IsCell n (U ×ˢ {b}) (A ×ˢ {b}) := by
  simpa using a.prod (point b)

end Cell.IsCell

namespace Cell.IsSplitCell
variable (p : IsSplitCell n U A C E)

include p in
omit [T2Space X] in
theorem swap : IsSplitCell n U C A E := by
  exact ⟨union_comm .. ▸ p.whole, p.other, p.face, (inter_comm ..).trans p.seam⟩

include p in
omit [T2Space X] in
theorem face_sub : A ⊆ U := subset_trans subset_union_left p.whole.1

include p in
/-- Extend a homeomorphism of one face over the split cells, respecting the other face. -/
theorem extend_face (q : IsSplitCell n V B D F) (e : CompactGraph A B) (h : e.Matches E F) :
    ∃ r : CompactGraph U V, r.Enlarges e ∧ r.Matches C D ∧ r.Matches E F := by
  let s := e.restrict p.face.1 q.face.1 h p.face.compact_boundary.isClosed
  have k : e.Enlarges s := e.enlarges_restrict ..
  obtain ⟨u, v⟩ := p.other.extend q.other s
  have d := e.agrees_compare u s k v (subset_of_eq p.seam) (subset_of_eq q.seam)
  obtain ⟨r, b⟩ := p.whole.extend q.whole (e.paste u d)
  refine ⟨r, b.trans (e.enlarges_left ..), (b.trans (e.enlarges_right ..)).matches, ?_⟩
  exact ((b.trans (e.enlarges_left ..)).trans k).matches

include p in
omit [T2Space Y] in
/-- Transport a split cell along a homeomorphism respecting both faces and their intersection. -/
theorem transfer (q : CompactGraph U V) (b : B ⊆ V) (d : D ⊆ V) (e : F ⊆ V)
    (u : q.Matches A B) (v : q.Matches C D) (w : q.Matches E F) : IsSplitCell n V B D F := by
  have t : B ∩ D = F := by
    ext x; constructor
    · rintro ⟨a, o⟩; obtain ⟨y, r⟩ := q.ran.mpr (b a)
      exact (w r).mp (p.seam ▸ ⟨(u r).mpr a, (v r).mpr o⟩)
    intro h; obtain ⟨y, r⟩ := q.ran.mpr (e h)
    have z := (w r).mpr h
    exact ⟨(u r).mp (p.face.1 z), (v r).mp (p.other.1 z)⟩
  have ub : F ⊆ B := subset_trans (subset_of_eq t.symm) inter_subset_left
  have ud : F ⊆ D := subset_trans (subset_of_eq t.symm) inter_subset_right
  exact ⟨p.whole.transfer (union_subset b d) q (q.matches_union u v),
    IsCell.of_restriction q p.face p.face_sub b ub u w,
    IsCell.of_restriction q p.other p.swap.face_sub d ud v w, t⟩

include p in
omit [T2Space Y] in
theorem image (f : X → Y) (u : ContinuousOn f U) (k : InjOn f U) :
    IsSplitCell n (f '' U) (f '' A) (f '' C) (f '' E) := by
  let q := CompactGraph.ofContinuousOn p.whole.compact f u rfl k
  have h (D : Set X) (b : D ⊆ U) : q.Matches D (f '' D) := by
    rintro x y r; obtain ⟨s, rfl⟩ := CompactGraph.ofContinuousOn_rel.mp (show q.rel _ _ from r)
    exact (k.mem_image_iff b s).symm
  exact p.transfer q (image_mono p.face_sub) (image_mono p.swap.face_sub)
    (image_mono (subset_trans p.face.1 p.face_sub)) (h _ p.face_sub) (h _ p.swap.face_sub)
    (h _ (subset_trans p.face.1 p.face_sub))

omit [T2Space Y] in
theorem prism (p : IsCell n U A) {a b : Y} (q : EmbeddedArc V a b) :
    IsSplitCell n (U ×ˢ V) (U ×ˢ {a}) ((U ×ˢ {b}) ∪ (A ×ˢ V)) (A ×ˢ {a}) := by
  have ne := q.ne
  refine ⟨?_, p.prod_singleton a, p.attach_collar q.reverse, ?_⟩
  · convert! p.prod q.isCell using 1; rw [prod_union]
    exact (union_assoc ..).symm.trans (union_comm ..)
  ext ⟨x, y⟩; constructor
  · rintro ⟨⟨k,h⟩, (⟨-,q'⟩|⟨q',-⟩)⟩
    · exact (ne ((show y = a from h).symm.trans q')).elim
    exact ⟨q', h⟩
  rintro ⟨k, v⟩; obtain rfl : y = a := v
  exact ⟨⟨p.1 k, rfl⟩, Or.inr ⟨k, q.left_mem⟩⟩

include p in
theorem exists_prism_model [T2Space Z] {u v : Z} (q : EmbeddedArc S u v) :
    ∃ r : CompactGraph U (A ×ˢ S), r.Enlarges (CompactGraph.prodSingleton p.face.compact u) ∧
      r.Matches C ((A ×ˢ {v}) ∪ (E ×ˢ S)) ∧ r.Matches E (E ×ˢ {u}) :=
  p.extend_face (prism p.face q) (CompactGraph.prodSingleton p.face.compact u)
    (CompactGraph.matches_prodSingleton ..)

end Cell.IsSplitCell

end

end OAI.Topology

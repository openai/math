import OAI.Topology.Prism

/-!
Compactness yields finite covers of plots and uniform subdivisions of segments.
-/

namespace OAI.Topology.AffinePlot

noncomputable section

open Set Filter Function

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {s u : Set E} {t : Set F}

structure Piece (s : Set E) where
  v : Set E
  cell : Cell v
  sub : v ⊆ s

def Cell.piece (hs : Cell s) : Piece s := ⟨s, hs, Subset.rfl⟩

abbrev Piece.i (p : Piece s) : p.v → s := Set.inclusion p.sub

inductive Covered (good : Piece s → Prop) : Set E → Prop
 | one (p : Piece s) (ok : ∀ q, q.v ⊆ p.v → good q) : Covered good p.v
 | union {a b} : Covered good a → Covered good b → Covered good (a ∪ b)
 | empty : Covered good ∅

namespace Covered
variable {g h : Piece s → Prop}

omit [FiniteDimensional ℝ E] in
lemma mono (c : Covered g u) (m : ∀ p, g p → h p) : Covered h u := by
  induction c with
  | one p o => exact .one p (fun q i => m q (o q i))
  | union _ _ a b => exact .union a b
  | empty => exact .empty

omit [FiniteDimensional ℝ E] in
lemma mono_within (c : Covered g u)
    (m : ∀ p, p.v ⊆ u → g p → h p) : Covered h u := by
  induction c with
  | one p o => exact .one p (fun q i => m q i (o q i))
  | union _ _ a b =>
    exact .union (a (fun _ i => m _ (i.trans subset_union_left)))
      (b (fun _ i => m _ (i.trans subset_union_right)))
  | empty => exact .empty

omit [FiniteDimensional ℝ E] in
lemma bind (c : Covered g u)
    (m : ∀ p : Piece s, (∀ q, q.v ⊆ p.v → g q) → Covered h p.v) : Covered h u := by
  induction c with
  | one p o => exact m p o
  | union _ _ a b => exact .union a b
  | empty => exact .empty

end Covered

def cover (s : Set E) : Filter (Piece s) where
  sets := {g | ∀ p : Piece s, Covered (· ∈ g) p.v}
  univ_sets p := .one p (fun _ _ => trivial)
  sets_of_superset c i p := (c p).mono (fun _ g => i g)
  inter_sets c d p :=
    (c p).bind fun q h => (d q).mono_within fun _ i k => ⟨h _ i, k⟩

omit [FiniteDimensional ℝ E] in
lemma cover_iff {g : Piece s → Prop} :
    (∀ᶠ p in cover s, g p) ↔ ∀ p : Piece s, Covered g p.v :=
  Iff.rfl

variable {X : Type} {P : AffinePlot X}

lemma Piecewise.cover {f : E → X} (h : P.Piecewise f s) :
    ∀ᶠ p in cover s, P.Admissible p.cell f := by
  refine cover_iff.mpr fun p => ?_
  suffices ∀ a ⊆ s, P.Piecewise f a → Covered (fun q : Piece s => P.Admissible q.cell f) a from
    this _ p.sub (h.restrict p.cell p.sub)
  intro a i k
  induction k with
  | one ha o => exact .one ⟨_,ha,i⟩ (fun _ j => o.mono j)
  | empty => exact .empty
  | union _ _ k l => exact .union (k (subset_union_left.trans i)) (l (subset_union_right.trans i))

lemma Covered.piecewise {f : E → X}
    (h : Covered (fun q : Piece s => P.Admissible q.cell f) u) :
    P.Piecewise f u := by
  induction h with
  | one p k => exact .one p.cell (k p Subset.rfl)
  | empty => exact .empty
  | union _ _ k l => exact .union k l

lemma Piecewise.of_cover (hs : Cell s) {f : E → X}
    (h : ∀ᶠ p in AffinePlot.cover s, P.Admissible p.cell f) :
    P.Piecewise f s := (cover_iff.mp h hs.piece).piecewise

def Segment (P : AffinePlot X) {s : Set E} (hs : Cell s) (f : s → X) :=
  ∃ g, P.Admissible hs g ∧ ∀ x : s, g x = f x

lemma Segment.admissible {hs : Cell s} {f : s → X} {g : E → X}
    (h : P.Segment hs f) (e : ∀ x : s, g x = f x) :
    P.Admissible hs g :=
  let ⟨_, k, h⟩ := h
  k.congr (fun x hx => (e ⟨x, hx⟩).trans (h _).symm)

lemma IsPlot.cover {f : s → X} (h : P.IsPlot f) :
    ∀ᶠ p in cover s, P.Segment p.cell (f ∘ p.i) :=
  let ⟨_, k, e⟩ := h
  k.cover.mono fun p o => ⟨_, o, fun x => e (p.i x)⟩

lemma IsPlot.of_cover (hs : Cell s) {f : s → X}
    (h : ∀ᶠ p in AffinePlot.cover s, P.Segment p.cell (f ∘ p.i)) :
    P.IsPlot f := by
  classical
  let g x := f (if hx : x ∈ s then ⟨x, hx⟩ else ⟨_, hs.nonempty.choose_spec⟩)
  have e (x : s) : g x = f x := by simp [g]
  exact ⟨g, Piecewise.of_cover hs (h.mono fun p k => k.admissible (fun x => e (p.i x))), e⟩

omit [FiniteDimensional ℝ F] in
lemma Covered.base_change {good : Piece t → Prop} {better : Piece s → Prop}
    (p : Piece s) (a : E →ᵃ[ℝ] F) {v : Set F} (h : Covered good v)
    (k : ∀ q, good q → ∀ r, r.v ⊆ p.v → MapsTo a r.v q.v → better r) :
    Covered better (p.v ∩ a ⁻¹' v) := by
  induction h with
  | empty => simp only [preimage_empty, inter_empty]; exact .empty
  | union _ _ d c => rw [preimage_union, inter_union_distrib_left]; exact .union d c
  | one q g =>
    rcases (p.v ∩ a ⁻¹' q.v).eq_empty_or_nonempty with e|n
    · rw [e]; exact .empty
    refine .one ⟨_, ⟨n, ?_, ?_⟩, inter_subset_left.trans p.sub⟩
      (fun r i => k q (g q Subset.rfl) r (i.trans inter_subset_left) (i.trans inter_subset_right))
    · exact p.cell.compact.inter_right (q.cell.compact.isClosed.preimage
          a.continuous_of_finiteDimensional)
    · exact p.cell.convex.inter (q.cell.convex.affine_preimage a)

omit [FiniteDimensional ℝ F] in
lemma IsPLMap.base_change {f : s → t} (l : IsPLMap f)
    {good : Piece t → Prop} (h : ∀ᶠ q in cover t, good q) :
    ∀ᶠ p in cover s, ∃ q a, good q ∧ (∀ x : p.v, (f (p.i x)).val ∈ q.v) ∧
      ∀ x : p.v, (f (p.i x)).val = (a : E →ᵃ[ℝ] F) x := by
  refine cover_iff.mpr fun p => (cover_iff.mp l.cover p).bind fun c m => ?_
  obtain ⟨_, ⟨a, e⟩, w⟩ := m c Subset.rfl
  have b (x : c.v) : (f (c.i x)).val = a x := (w x).symm.trans (e x.prop)
  let d : Piece t :=
    ⟨a '' c.v, ⟨c.cell.nonempty.image _, c.cell.compact.image a.continuous_of_finiteDimensional,
      c.cell.convex.affine_image _⟩, by
      rintro _ ⟨x, hx, rfl⟩
      exact (b ⟨x, hx⟩) ▸ (f (c.i ⟨x, hx⟩)).prop⟩
  rw [← inter_eq_self_of_subset_left (show c.v ⊆ a ⁻¹' d.v from subset_preimage_image _ _)]
  exact Covered.base_change c a (cover_iff.mp h d) (by
    intro q g r i j
    have w' (x : r.v) : (f (r.i x)).val = a x := b ⟨_, i x.prop⟩
    exact ⟨q, a, g, fun x => (w' x).symm ▸ j x.prop, w'⟩)

lemma Covered.to_cover {g : Piece s → Prop} (h : Covered g s) :
    ∀ᶠ p in cover s, g p := by

  have b : Covered (fun p : Piece s => ∀ r, r.v ⊆ p.v → g r) s :=
    h.bind fun p k => .one p (fun _ i _ j => k _ (j.trans i))
  refine cover_iff.mpr fun p => ?_
  rw [← inter_eq_self_of_subset_left
    (show p.v ⊆ (AffineMap.id ℝ E) ⁻¹' s from p.sub)]
  exact b.base_change p (.id ..) (fun _ k _ _ m => k _ m)

lemma cover_uniform (hs : Cell s) {ι : Type*} {l : Filter ι} {g : ι → Piece s → Prop}
    (h : ∀ᶠ p in cover s, ∀ᶠ i in l, ∀ q, q.v ⊆ p.v → g i q) :
    ∀ᶠ i in l, ∀ᶠ p in cover s, g i p := by
  suffices ∀ u, Covered (fun p : Piece s => ∀ᶠ i in l, ∀ q, q.v ⊆ p.v → g i q) u →
      ∀ᶠ i in l, Covered (g i) u from
    (this _ (cover_iff.mp h hs.piece)).mono fun _ c => c.to_cover
  intro _ c
  induction c with
  | one p k => exact (k p Subset.rfl).mono fun _ j => .one p j
  | union _ _ a b => exact (a.and b).mono fun _ e => .union e.1 e.2
  | empty => exact Eventually.of_forall fun _ => .empty

omit [FiniteDimensional ℝ E] in
lemma Covered.finite {g : Piece s → Prop} (h : Covered g u) :
    ∃ a : Set (Piece s), a.Finite ∧ (∀ p ∈ a, g p) ∧ (⋃ p ∈ a, p.v) = u := by
  induction h with
  | one p k =>
    exact ⟨{p}, finite_singleton _, by rintro _ rfl; exact k _ Subset.rfl, by simp⟩
  | union _ _ i j =>
    obtain ⟨a, ha, ka, rfl⟩ := i
    obtain ⟨b, hb, kb, rfl⟩ := j
    exact ⟨a ∪ b, ha.union hb, fun p h => h.elim (ka _) (kb _), biUnion_union ..⟩
  | empty => exact ⟨∅,finite_empty,by simp⟩

omit [FiniteDimensional ℝ E] in
lemma cover_finite (hs : Cell s) {g : Piece s → Prop} (h : ∀ᶠ p in cover s, g p) :
    ∃ a : Set (Piece s), a.Finite ∧ (∀ p ∈ a, g p) ∧ (⋃ p ∈ a, p.v) = s :=
  (cover_iff.mp h hs.piece).finite

end

end OAI.Topology.AffinePlot

module

public import OAI.NumberTheory.Langlands.DG.Graph.Rep.Span
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Twinned
public import OAI.NumberTheory.Langlands.LatticeModifications.Scan

/-!
# Resolving edges and vertices at once

A rule for pruning a raw seed graph: a representative per vertex class,
a representative per germ on allowed ('gap') pairs of retained vertices,
no edges elsewhere. A criterion in terms of stroke *equalities* for
resolution by this pruning; uses transport between twins by edges
(`Twinned`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory DG Enlarge Filter

variable {C A T : Type*} [Category* C] [Category* A] [Category* T]
variable {G J : Graph} {R : Roll G T A} {x : G.Rep C}

namespace Scan

def prune (u : Graph.Map J G) (s : Scan x R) : Scan (x.pre u) (R.pre u) where
  sees {i j} := s.sees (i := u.obj i) (j := u.obj j)

variable [Preadditive C] [Preadditive A]

lemma Detects.prune (u : Graph.Map J G) {l : Filter T}
    {s : Scan x R} (h : s.Detects l) : (s.prune u).Detects l where
  refl := h.refl
  stroke e := h.stroke (u.map e)
  zero := h.zero
  add := h.add
  seq := h.seq
  inv := h.inv
  live i := h.live (u.obj i)
  eq := h.eq
  iso := h.iso

end Scan

namespace Faces

structure Rule (G : Graph) where
  twin : G.Obj → G.Obj → Prop
  gap : G.Obj → G.Obj → Prop
  same {i j} : G.edge i j → G.edge i j → Prop
  twins : Equivalence twin
  sameness {i j} : Equivalence (same (i := i) (j := j))

/-- Which vertices, and which edges between the kept vertices. -/
structure Cut (G : Graph) where
  vertex : G.Obj → Prop
  edge {i j : Subtype vertex} : G.edge i j → Prop

abbrev Cut.graph (c : Cut G) : Graph :=
  ⟨Subtype c.vertex, fun i j => Subtype (c.edge (i := i) (j := j))⟩

abbrev Cut.incl (c : Cut G) : Graph.Map c.graph G := ⟨fun i => i.val, fun e => e.val⟩

structure Rule.Picks (r : Rule G) (c : Cut G) : Prop where
  vertex (i : G.Obj) : ∃! j, c.vertex j ∧ r.twin i j
  edge {i j : Subtype c.vertex} (h : r.gap i j) (e : G.edge i j) :
    ∃! f, c.edge (i := i) (j := j) f ∧ r.same e f
  gap {i j : Subtype c.vertex} (e : G.edge i j) :
    c.edge (i := i) (j := j) e → r.gap i j

private lemma reps {X : Type*} {r : X → X → Prop} (hr : Equivalence r) :
    ∃ q : X → Prop, ∀ i, ∃! j, q j ∧ r i j := by
  let s : Setoid X := ⟨r,hr⟩
  let mk := Quotient.mk s
  refine ⟨fun j => (mk j).out = j, fun i => ⟨(mk i).out, ?_, ?_⟩⟩
  · have a : mk (mk i).out = mk i := Quotient.out_eq _
    exact ⟨congrArg _ a, Quotient.exact a.symm⟩
  · intro j h
    exact h.1.symm.trans (congrArg _ (Quotient.sound h.2).symm)

theorem Rule.exists_picks (r : Rule G) : ∃ c, r.Picks c := by
  obtain ⟨q,h⟩ := reps r.twins
  choose g t using fun i j => reps (r.sameness (i := i) (j := j))
  refine ⟨⟨q, fun {i j} e => g i j e ∧ r.gap i j⟩, h, ?_, fun _ h => h.2⟩
  intro i j a e
  obtain ⟨f,⟨b,d⟩,u⟩ := t i j e
  exact ⟨f, ⟨⟨b,a⟩,d⟩, fun z k => u z ⟨k.1.1,k.2⟩⟩

abbrev Rule.pre (r : Rule G) (u : Graph.Map J G) : Rule J where
  twin i j := r.twin (u.obj i) (u.obj j)
  gap i j := r.gap (u.obj i) (u.obj j)
  same e f := r.same (u.map e) (u.map f)
  twins := r.twins.comap u.obj
  sameness := r.sameness.comap u.map

/-- For edge-only pruning; use `Picks` to get every vertex back. -/
abbrev Rule.edgesOnly (r : Rule G) : Rule G :=
  { r with twin := Eq, twins := ⟨Eq.refl, Eq.symm, Eq.trans⟩ }

variable [Preadditive C] [Preadditive A]

structure Rule.Display (r : Rule G) (R : Roll G T A) : Prop where
  twin : Twinned R r.twin
  same {i j} (e f : G.edge i j) : r.same e f → ∀ t, R.stroke e t = R.stroke f t
  zero {i j} (e : G.edge i j) : ¬ r.gap i j → ∀ t, R.stroke e t = 0

def EdgeSurj (u : Graph.Map J G) : Prop :=
  ∀ i j, Function.Surjective (u.map (i := i) (j := j))

variable {r : Rule G} {c : Cut G} {s : Scan x R} {l : Filter T}

namespace Rule.Display

theorem pre (d : r.Display R) {u : Graph.Map J G} (a : EdgeSurj u) :
    (r.pre u).Display (R.pre u) where
  same e f := d.same (u.map e) (u.map f)
  zero e := d.zero (u.map e)
  twin := by
    obtain ⟨step,L,Q⟩ := d.twin
    choose rep eq using fun i j => a i j
    refine ⟨fun h => rep _ _ (step h), ?_, ?_⟩
    · intro i j h k t
      simpa only [Roll.pre, eq] using L h k t
    · intro i i' j j' h k e
      obtain ⟨f,q⟩ := Q h k (u.map e)
      exact ⟨rep _ _ f, by simpa only [Roll.pre, eq] using q⟩

theorem edgesOnly (d : r.Display R) : r.edgesOnly.Display R where
  same := d.same
  zero := d.zero
  twin := by
    have k {i j} (h : r.edgesOnly.twin i j) : r.twin i j :=
      (show i = j from h) ▸ (r.twins.refl j)
    obtain ⟨step,L,Q⟩ := d.twin
    exact ⟨fun h => step (k h), fun h h' => L (k h) (k h'), fun h h' => Q (k h) (k h')⟩

theorem resolves (d : r.Display R) (pc : r.Picks c) (h : s.Detects l) :
    x.Resolves c.incl := by
  -- Edges between retained vertices.
  have spans (i j : c.graph.Obj) (e : G.edge (c.incl.obj i) (c.incl.obj j)) :
      (x.pre c.incl).Span (x.map e) := by
    by_cases g : r.gap (c.incl.obj i) (c.incl.obj j)
    · obtain ⟨f,⟨b,a⟩,_⟩ := pc.edge (i := i) (j := j) g e
      have eq : x.map e = x.map f := by
        apply h.eq
        filter_upwards [h.live (c.incl.obj i), h.live (c.incl.obj j)] with t m n
        exact ⟨_, h.stroke e m n, d.same e f a t ▸ h.stroke f m n⟩
      rw [eq]
      exact .edge (X := x.pre c.incl) (⟨f,b⟩ : c.graph.edge i j)
    · have eq : x.map e = 0 := by
        apply h.eq
        filter_upwards [h.live (c.incl.obj i), h.live (c.incl.obj j)] with t m n
        exact ⟨_, h.stroke e m n, d.zero e g t ▸ h.zero m n⟩
      rw [eq]
      exact .zero
  -- Vertex duplicate isomorphisms.
  obtain ⟨step,L,Q⟩ := d.twin
  have inv {i j} (a : r.twin i j) (b : r.twin j i) :
      x.map (step a) ≫ x.map (step b) = 𝟙 _ := by
    apply h.eq
    filter_upwards [h.live i, h.live j] with t m n
    exact ⟨_, h.seq (h.stroke _ m n) (h.stroke _ n m), L a b t ▸ h.refl m⟩
  have picks (i) : ∃ j, r.twin i (c.incl.obj j) := by
    obtain ⟨j,⟨b,a⟩,_⟩ := pc.vertex i
    exact ⟨⟨j,b⟩,a⟩
  choose rep k using picks
  let iso (i) : x.obj (c.incl.obj (rep i)) ≅ x.obj i :=
    ⟨x.map (step (r.twins.symm (k i))), x.map (step (k i)), inv .., inv ..⟩
  refine Graph.Rep.resolves_of x c.incl rep iso (fun _ => .edge _) (fun i => spans _ i _) ?_
  -- Transport.
  intro i j e
  obtain ⟨f,q⟩ := Q (k i) (k j) e
  have eq : x.map e ≫ (iso j).inv = (iso i).inv ≫ x.map f := by
    apply h.eq
    filter_upwards [h.live i, h.live j, h.live (c.incl.obj (rep i)),
      h.live (c.incl.obj (rep j))] with t m n a b
    exact ⟨_, h.seq (h.stroke e m n) (h.stroke (step (k j)) n b),
      q t ▸ h.seq (h.stroke (step (k i)) m a) (h.stroke f a b)⟩
  rw [eq, Iso.hom_inv_id_assoc]
  exact spans _ _ f

/-- One graph already reduced to another via v; scan the latter and prune there. -/
theorem extends_resolves (d : r.Display R) (pc : r.Picks c)
    {g : J.Rep C} {v : Graph.Map G J} (rv : g.Resolves v)
    {b : Scan (g.pre v) R} (h : b.Detects l) :
    g.Resolves (c.incl.comp v) :=
  rv.trans (d.resolves pc h)

end Rule.Display
end Faces
end OAI.NumberTheory.Langlands.LatticeModifications

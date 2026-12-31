module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stack.Descent

/-! # Splitting on all representatives -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stack

open DG CategoryTheory Filter Limits

variable {ι : Type} {L : Lab ι}
  {I : Type} {U : UFrame I}
  {J : I → Type} {V : ∀ i, UFrame (J i)}
  {K : Type} {W : UFrame K}
  {s : Stack U V W L} {d : ℕ}

namespace Tier

variable (t : s.Tier)

/-- Comparison with a clean representative. -/
structure Rep (a : s.Link) where
  m : s.Mop a.x
  up : a.y ⟶ t.send.ob m.y
  down : t.send.ob m.y ⟶ a.y
  up_eq : a.Aligned (t.link m.y) m.out up
  down_eq : (t.link m.y).Aligned a m.inc down

variable {t} {a b : s.Link} {p : s.F.cat ⟶ s.N.cat}

private theorem whisk {A : Type} [Category* A]
    {a a' b b' c c' d d' : A}
    {x : a ⟶ a'} {y : d ⟶ d'} {u : a ≅ b} {u' : a' ≅ b'}
    {k : b ≅ c} {k' : b' ≅ c'} {v : d ≅ c} {v' : d' ≅ c'}
    (e : (u.inv ≫ x ≫ u'.hom) ≫ k'.hom = k.hom ≫ v.inv ≫ y ≫ v'.hom) :
    x ≫ (u' ≪≫ k' ≪≫ v'.symm).hom = (u ≪≫ k ≪≫ v.symm).hom ≫ y := by
  have := congrArg (fun f => u.hom ≫ f ≫ v'.inv) e
  simpa [Category.assoc] using this

variable [BookLaw] (g : s.Good d)

include g in
omit [BookLaw] in
theorem rep (t : s.Tier) (a : s.Link) : Nonempty (t.Rep a) := by
  obtain ⟨m⟩ := g.mop a.x
  obtain ⟨u,e⟩ := a.lift (t.link m.y) m.out
  obtain ⟨v,f⟩ := (t.link m.y).lift a m.inc
  exact ⟨⟨m,u,v,e,f⟩⟩

def Rep.nestedIso (r : t.Rep a) :
    s.N.q.h.obj a.y ≅ s.N.q.h.obj (t.send.ob r.m.y) where
  hom := s.N.q.h.map r.up
  inv := s.N.q.h.map r.down
  hom_inv_id := by
    rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact (r.up_eq.comp r.down_eq).eq_of_eventually g a.id r.m.section_eq
  inv_hom_id := by
    rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact (r.down_eq.comp r.up_eq).eq_of_eventually g (t.link _).id r.m.retract

include g in
theorem coherent (r : t.Rep a) (s' : t.Rep b)
    {u : a.x ⟶ b.x} {v : a.y ⟶ b.y} (h : a.Aligned b u v) :
    ∃ f : r.m.y ⟶ s'.m.y,
      s.incl.h.map f = r.m.inc ≫ u ≫ s'.m.out ∧
      s.N.q.h.map (t.send.h.map f) = s.N.q.h.map (r.down ≫ v ≫ s'.up) := by
  have := s.incl_full
  obtain ⟨f,e⟩ := s.incl.h.map_surjective (X := r.m.y) (Y := s'.m.y)
    (r.m.inc ≫ u ≫ s'.m.out)
  exact ⟨f,e,(t.aligned f).eq_of_eventually g (r.down_eq.comp (h.comp s'.up_eq))
    (.of_forall fun k => congrArg (s.F.speck · k) e)⟩

def Rep.app (k : t.Compares p) (r : t.Rep a) :
    p.h.obj (s.F.ob a.x) ≅ s.N.ob a.y :=
  p.h.mapIso (r.m.flatIso g) ≪≫ k.app r.m.y ≪≫ (r.nestedIso g).symm

theorem square (k : t.Compares p) (r : t.Rep a) (s' : t.Rep b)
    {u : a.x ⟶ b.x} {v : a.y ⟶ b.y} (h : a.Aligned b u v) :
    p.h.map (s.F.q.h.map u) ≫ (s'.app g k).hom =
      (r.app g k).hom ≫ s.N.q.h.map v := by
  obtain ⟨f,e,w⟩ := coherent g r s' h
  have z := k.hom.naturality f
  rw [Functor.comp_map, Functor.comp_map, Functor.comp_map, e, w] at z
  change p.h.map (s.F.q.h.map (r.m.inc ≫ u ≫ s'.m.out)) ≫ _ =
    _ ≫ s.N.q.h.map (r.down ≫ v ≫ s'.up) at z
  simp only [Functor.map_comp] at z
  unfold Rep.app
  exact whisk z

end Tier

theorem Good.solution [BookLaw] [RoofLaw] (g : s.Good d) :
    ∃ p, Nonempty (s.Computes p) := by
  obtain ⟨t⟩ := g.tier
  obtain ⟨p,⟨k⟩⟩ := g.desc t
  let f a := (t.rep g a).some
  exact ⟨p, ⟨⟨fun a => (f a).app g k, fun _ _ => Tier.square g k _ _⟩⟩⟩

theorem solution [BookLaw] [RoofLaw] : SplitLaw where
  exists_computes := Good.solution

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stack

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Concourse.Clamp

/-!
# Outlets to an ambient pad

For any given spot, read it on the ambient palette by retracting to
a single-card record, walking to a richer pad, and entering. The
richer pad can be **any** fitted pad at no earlier tempo.

These roads give unique arrows: essentially by the clamping law
which compares any two choices of record on the last card.
We prove extension along weave and walk.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo
open ArithmeticIntersections Arith Supply Emission Rush _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.CategoryTheory
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

namespace Concourse
variable [VelocityKit.{0}] {W : Palace S} {x : Concourse W} {G K L : Face}
  {A : x.Spot G} {B : x.Spot K} {C : x.Spot L} {i j k : x.Pad}

variable [Serre.Available.{0}] [W.Installed]

structure Spot.Outlet (A : x.Spot G) (i : x.Pad) (e : A.venue.C ⟶ (x.hub x.ambient i).C) :
    Prop where
  fit : x.Fits x.ambient i
  le : A.tempo ≤ i.tempo
  via : ∃ j, A.Last j ∧ A.incl j ≫ e = x.walk G j i ≫ x.enter G x.ambient i

namespace Open
variable [DayLaw] (p : x.Open)
include p

lemma link (A : x.Spot G) (f : x.Fits x.ambient i) (h : A.tempo ≤ i.tempo) :
    ∃ e, A.Outlet i e := by
  obtain ⟨j,b⟩ := A.has_last
  let := p.last_iso b
  exact ⟨_, f,h,j,b, IsIso.hom_inv_id_assoc (A.incl j) _⟩

lemma outlet [Theme.GrowLaw] (A : x.Spot G) :
    ∃ i e, A.Outlet i e ∧ A.tempo = i.tempo := by
  obtain ⟨i,f,h⟩ := p.roof A
  obtain ⟨e,l⟩ := p.link A f h.ge
  exact ⟨_, _, l, h.symm⟩

variable [Theme.GrowLaw] [BareLaw]

omit [DayLaw] in
lemma walk_comp (t : x.P.Thin G x.ambient)
    (f : x.Fits G i) (g : x.Fits G j) (h : x.Fits G k) (a : i.tempo ≤ j.tempo) (b : j.tempo ≤ k.tempo) :
    x.walk G i j ≫ x.walk G j k = x.walk G i k :=
  (p.tracks t).comp f g h a b

omit [DayLaw] in
lemma postwalk {e} (a : A.Outlet i e) (g : x.Fits x.ambient j) (h : i.tempo ≤ j.tempo) :
    A.Outlet j (e ≫ x.walk x.ambient i j) := by
  obtain ⟨k,b,s⟩ := a.via
  refine ⟨g,a.le.trans h,k,b,?_⟩
  rw [←Category.assoc, s, Category.assoc, (p.across A.thin (.self ..) a.fit g h).w,
    ←Category.assoc, p.walk_comp A.thin b.fit (a.fit.earlier A.thin) (g.earlier A.thin)
      (b.tempo.le.trans a.le) h]

variable [BookLaw] [SealLaw]

lemma through {e} (a : A.Outlet i e) (c : A.Anchor j) :
    A.incl j ≫ e = x.walk G j i ≫ x.enter G x.ambient i := by
  obtain ⟨k,b,s⟩ := a.via
  rw [← p.anchor c b.toAnchor (b.le c), Category.assoc,s, ←Category.assoc,
    p.walk_comp A.thin c.fit b.fit (a.fit.earlier A.thin)
      (b.le c).1 (b.tempo.le.trans a.le)]

lemma unique {e f} (a : A.Outlet i e) (b : A.Outlet i f) : e = f := by
  obtain ⟨j,c,s⟩ := a.via
  let := p.last_iso c
  rw [← cancel_epi (A.incl j), s, p.through b c.toAnchor]

private lemma pregrow {B : x.Spot G} {e} (a : A.Weaves B) (b : B.Outlet i e) :
    A.Outlet i (A.next B ≫ e) := by
  obtain ⟨j,c⟩ := A.has_last
  refine ⟨b.fit,a.le.trans b.le,j,c,?_⟩
  rw [← Category.assoc, p.incl_next c.toAnchor a, p.through b (c.extend a)]

private lemma preentry (t : x.P.Thin G K) {e} (b : B.Outlet i e) :
    (B.earlier t).Outlet i ((B.earlier t).next B ≫ e) := by
  obtain ⟨j,c,s⟩ := b.via
  refine ⟨b.fit,b.le,j,c.earlier t,?_⟩
  rw [←Category.assoc, ←p.enter_incl t c, Category.assoc, s, ← Category.assoc,
    (p.across t B.thin c.fit (b.fit.earlier B.thin) (c.tempo.le.trans b.le)).w, Category.assoc,
    p.enter_comp t B.thin b.fit]

lemma preweave (a : A.Weaves B) {e} (b : B.Outlet i e) :
    A.Outlet i (A.next B ≫ e) := by
  rw [← p.comp a.split (B.from_earlier a.thin), Category.assoc]
  exact p.pregrow a.split (p.preentry a.thin b)

lemma prewalk (t : x.P.Thin G x.ambient) (f : x.Fits G j) (g : x.Fits G k)
    (l : j.tempo ≤ k.tempo)
    {e : (x.hub G k).C ⟶ (x.hub x.ambient i).C}
    (a : (x.stop t g).Outlet i e) :
    (x.stop t f).Outlet i (x.walk G j k ≫ e) := by
  have h := (last_stop t g).tempo.le.trans a.le
  refine ⟨a.fit,(last_stop t f).tempo.ge.trans (l.trans h),j,last_stop t f,?_⟩
  have id₁ : (x.stop t f).incl j = 𝟙 _ := by
    have r := p.id (x.stop t f)
    exact r
  have id₂ : (x.stop t g).incl k = 𝟙 _ := by
    have r := p.id (x.stop t g)
    exact r
  have q : e = x.walk G k i ≫ x.enter G x.ambient i := by
    have z := p.through a (last_stop t g).toAnchor
    rw [id₂, Category.id_comp] at z
    exact z
  rw [id₁, Category.id_comp, q, ←Category.assoc, p.walk_comp t f g (a.fit.earlier t) l h]

end Open
end Concourse
end OAI.NumberTheory.Langlands.LatticeModifications.Solo

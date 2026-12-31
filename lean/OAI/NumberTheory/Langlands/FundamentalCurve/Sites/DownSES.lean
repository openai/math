module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.HOne
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.Down.DownVia
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Loc
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CoverMap

/-! Descent of exact sequences under a Deck action. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites
open CategoryTheory
variable {k : Type} [CommRing k] {D : Display k} {G : Type} [Group G]
  {S : Deck D G} {R : Type} [Field R]
  {A C B : D.Testᵒᵖ ⥤ ModuleCat.{1} R}

namespace SES

/-- Equivariance on an exact sequence. -/
structure Action (e : SES D.J A C B) (S : Deck D G) where
  a : S.Down A
  c : S.Down C
  b : S.Down B
  i : a.Maps c e.i
  p : c.Maps b e.p

namespace Action
variable {e : SES D.J A C B} (t : e.Action S)

/-- Twist by a character. -/
def twist (w : G →* R) : e.Action S where
  a := t.a.twist w
  c := t.c.twist w
  b := t.b.twist w
  i := t.i.twist w
  p := t.p.twist w

/-- Restrict action. -/
def via {H : Type} [Group H] (u : H →* G) : e.Action (S.pre u) where
  a := t.a.via u
  c := t.c.via u
  b := t.b.via u
  i := t.i.via u
  p := t.p.via u

variable [IsSite D]

/-- Descended short exact sequence. -/
def seq : SES S.quot.J t.a.pre t.c.pre t.b.pre where
  i := t.i.hom
  p := t.p.hom
  inj X := e.inj (S.up X)
  exact X := e.exact (S.up X)
  surj {X} x := by
    rw [← locally_iff_loc]
    refine (locally_iff_loc.mpr (e.surj (X := S.up X) x)).map S.incl ?_
    intro Y f h Z g
    obtain ⟨y,hy⟩ := h
    change S.Arr (S.up Z) Y at g
    refine ⟨t.c.res g y, ?_⟩
    change appm e.p _ _ = t.b.res (S.comp g (S.unit f)) x
    erw [← t.p, hy, t.b.res_comp, t.b.res_unit]

end Action
end SES

variable [IsSite D]

lemma DisplayMap.liftsCovers {D' : Display k} [IsSite D'] (F : DisplayMap D D') :
    Hyper.Lifts F.functor D.J D'.J := fun _ _ => F.pull_mem

namespace Deck.Down

/-- Restrict cohomology from the quotient to the display. -/
def restrict (a : S.Down A) : H1 S.quot.J a.pre →ₗ[R] H1 D.J A :=
  H1.map S.incl.liftsCovers a.iso.inv

/-- Restrict cohomology along a subgroup inclusion. -/
def viaH {H J : Type} [Group H] [Group J] (a : S.Down A)
    (u : H →* G) {v : J →* G} (i : J →* H) (h : u.comp i = v) :
    H1 (S.pre u).quot.J (a.via u).pre →ₗ[R] H1 (S.pre v).quot.J (a.via v).pre :=
  H1.map (S.viaMap u i h).liftsCovers (𝟙 _)

end Deck.Down

namespace SES.Action
variable [CharZero R] {e : SES D.J A C B} (t : e.Action S)

lemma restrict_boundary (x) :
    t.a.restrict (t.seq.boundary x) = e.boundary (t.b.invariants x).val :=
  t.seq.natural e _ t.a.iso.inv t.c.iso.inv t.b.iso.inv (fun _ _ => rfl) (fun _ _ => rfl) x

variable {H J : Type} [Group H] [Group J]

lemma via_boundary (u : H →* G) {v : J →* G} (i : J →* H) (h : u.comp i = v) (x y)
    (eq : ((t.via u).b.invariants x).val = ((t.via v).b.invariants y).val) :
    t.a.viaH u i h ((t.via u).seq.boundary x) = (t.via v).seq.boundary y :=
  ((t.via u).seq.natural (t.via v).seq (S.viaMap u i h).liftsCovers (𝟙 _) (𝟙 _) (𝟙 _)
    (fun _ _ => rfl) (fun _ _ => rfl) x).trans
    (congrArg _ ((t.via v).b.invariants.injective (Subtype.ext eq)))

lemma boundary_zero (x) (y : Deck.fixed t.c.pull) (hy : Γₘ.map e.p y.val = (t.b.invariants x).val) :
    t.seq.boundary x = 0 := by
  have h : Γₘ.map t.seq.p (t.c.invariants.symm y) = x :=
    t.b.invariants.injective (Subtype.ext hy)
  rw [← h, t.seq.boundary_zero]

end SES.Action
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Pull

/-! Positive movement stamps. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Rees

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U F G m} {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Trolley h M}

structure XSeal (q : Tint t) (f : h.seed ⥤ Row M h.X.Obj) where
  letX v : LX q v (f.obj v)
  move {v w} (e : h.Edge v w) :
    MovedX (letX v) (letX w) e (f.map (Shuttle.catchEdge _ _ e)).src

structure YSeal (f : Gilt t ⥤ Row M h.Y.Obj) where
  letY a : LY a (f.obj a)
  move {a b} (g : Shift a b) : MovedY (letY a) (letY b) g (f.map g.hom).src

def XSeal.back {q : Tint t} {f f'} (s : XSeal q f) (k : f' ≅ f) : XSeal q f' where
  letX v := backX (s.letX v) (k.app v)
  move e := (s.move e).back (congrArg Row.Hom.src (k.hom.naturality _))

def YSeal.back {f f'} (s : YSeal (t := t) f) (k : f' ≅ f) : YSeal f' where
  letY a := backY (s.letY a) (k.app a)
  move g := (s.move g).back (congrArg Row.Hom.src (k.hom.naturality _))

abbrev XNick (h : Perch x U F G m) (M : Type) := Nick M h.R h.X
abbrev YNick (h : Perch x U F G m) (M : Type) := Nick M h.R (h.tX.Rep h.Y)

@[instance_reducible]
def seedPanel (b : XNick h M) : h.seed ⥤ Row M h.X.Obj :=
  (b.map (atGens h.X)).play

abbrev StampX (q : Tint t) (b : XNick h M) := XSeal q (seedPanel b)
abbrev StampY (t : Trolley h M) (a : YNick h M) := YSeal (panel (sill t) a)

variable (t) (z : h.Hull M)

abbrev sample (a : Gilt t) : Row M h.Y.Obj :=
  (z.SAt a.x).eval (h.run.obj a.s)

abbrev track {a b : Gilt t} (g : Shift a b) :
    (sample t z a).src ⟶ (sample t z b).src :=
  z.cross g.e g.arrow

/-- Voucher fields repacked and indices restricted. -/
structure Label where
  y a : LY a (sample t z a)
  rides {a b} (g : Shift a b) : MovedY (y a) (y b) g (track t z g)
  x (q : Tint t) : StampX q (z.T q.val)

attribute [local irreducible] Perch.Hull.cross DGCat.instCategoryObj
  DGCat.instPreadditiveObj tw atV

lemma label_iff : Nonempty (Label t z) ↔ Nonempty (t.Voucher z) := by
  constructor
  · rintro ⟨c⟩
    exact ⟨{
      Y := fun v p hp => c.y ⟨v, p, hp⟩
      X := fun v q hq => (c.x ⟨q,hq⟩).letX v
      moveY := fun {v w p p'} hv hw e {f} g =>
        @c.rides ⟨v,p,hv⟩ ⟨w,p',hw⟩ ⟨e, f, g⟩
      moveX := fun hq e => (c.x ⟨_,hq⟩).move e
    }⟩
  · rintro ⟨c⟩
    exact ⟨{
      y := fun a => c.Y _ _ a.ok
      rides := fun {a b} g => c.moveY a.ok b.ok g.e g.go
      x := fun q => ⟨(c.X · _ q.property), c.moveX q.property⟩
    }⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

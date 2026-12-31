module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Twins
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Positive

/-! # Bond: seed-wise criterion for issuing static bills -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver

open Peak PIT Supply Lab Wall Rees
variable {r : Roster} {S : Shape r}
  {I : Type} {M : Machine I} {x y : Pod S M}
open DG _root_.CategoryTheory Cache Kiosk

variable {H : Heart} {K : Type} {w : Kiosk M} {A : Mint H} {b : Bourse x y H K}
variable {X : DGCat.{0}} {px : Deck x} {py : Deck y} {c j : ℚ}

/-- β on the whole outer aisle (either lane). -/
@[instance_reducible]
def draft {i : Peak.Side} {d : Deck (passive x y i)} {s : w.Source A b.base c i d}
    (o : Oxygen A b j s) :
    Row K (Pad (w.rack x y c i d).x.d ⥤ ((active x y i).test.Rep A.metal.C).Obj) :=
  ⟨s.pref, _, o.beta⟩

namespace Twins

def High (w : Kiosk M) (py : Deck y) (c : ℚ) (a : py.Line) :=
  ∀ s, w.cy y c s (py.f.obj a)

@[instance_reducible]
def column (x : Pod S M) (a : py.Line) (e : High w py c a) :
    w.Seed ⥤ Pad (w.rack x y c .X py).x.d :=
  Pad.mkFunctor _ (𝟭 _) ((Functor.const _).obj a) e

@[instance_reducible]
def slice (x : Pod S M) (a : py.Line) (e : High w py c a) :
    Gate w x c ⥤ (w.rack x y c .X py).trip :=
  Pad.mkFunctor _ (Pad.fst _ ⋙ column x a e) (Pad.snd _) (fun z => z.ok)

variable (u : Twins w A b c j px py) (a : py.Line) (e : High w py c a)

@[instance_reducible]
def atColumn :
    Row K (w.Seed ⥤ (x.test.Rep A.metal.C).Obj) :=
  (draft u.rox).map ((Functor.whiskeringLeft _ _ _).obj (column x a e))

@[instance_reducible]
def peek (gx : Enh (x.test.Rep A.metal.C) X) :
    Row K (w.Seed ⥤ X.Obj) :=
  (u.atColumn a e).map ((Functor.whiskeringRight _ _ _).obj gx.h)

/-- Conditions on the new T source at a static packet. -/
structure Open : Prop where
  admits {z z'} (v : z ⟶ z') (m) : TapeFor (py.f.obj a) v m →
    u.right.chosen _ _ ((slice x a e).map v) m
  add : (column x a e ⋙ u.right.pref).Additive

end Twins

class BondLaw : Prop where
  sign {r : Roster} {S : Wall.Shape r}
      {I : Type} {M : Machine I} {x y : Pod S M}
      {H : Heart} {K : Type} {w : Kiosk M} {A : Mint H} {b : Bourse x y H K}
      {px : Deck x} {py : Deck y} {c j : ℚ}
      (u : Twins w A b c j px py) (a : py.Line) (e : Twins.High w py c a)
      {X : DGCat.{0}} [Stable X] (gx : Enh (x.test.Rep A.metal.C) X)
      (g : Nick K (cpx w.Seed) X) :
    (w.rack x y c .X py).Valid →
    A.Good 1 →
    u.Open a e →
    (u.peek a e gx).Across Rees.Quiet (u.peek a e gx) →
    Nonempty (g.map (atGens _) ≅ u.peek a e gx) →
      u.TGamma gx a g

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver

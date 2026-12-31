module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Currency
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Tag
public import OAI.NumberTheory.Langlands.LatticeModifications.Sightline
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Spinning

/-! # Paying a frame -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open Probe
variable {H J : Heart} {Y : Mint H} {Z : Mint J}
variable {G : Graph} {σ : Type} {d : σ → ℕ} {C : DGCat.{0}} [Stable C]
variable {R : Roll G (Line ℚ d) H.C}

abbrev paidCell (Y : Mint H) (l : Light C Y.metal d) (t) :=
  (cell l t).seq Y.H0

abbrev stampCash (y : Y.Tails) {g : G.Rep C.Obj} {l : Light C Y.metal d}
    (x : Light.Frame l (R.post Y.up) g)
    (i t) (u : R.live i t) :
    IsoA (paidCell Y l t (g.obj i)) (R.obj i t) :=
  (Y.H0.iso (acIso (x.iso i t u))).trans (y.settle.app (R.obj i t))

def isoA {C : Ac} {x y : C} (i : x ≅ y) : IsoA x y :=
  ⟨i.hom,i.inv,i.hom_inv_id,i.inv_hom_id⟩

abbrev us {A B : Ac} (V : AF A B) : A ⥤ B where
  obj := V.obj
  map := V.map
  map_id := V.map_aid
  map_comp := V.map_seq

section
variable {ι : Type} {L : Lab ι} {A : Scene L} {m : Seal.Mode}
variable {F : (A.sec m).C ⟶ C}
  {j : Light (A.sec m).C Y.metal d} {k : Light C Y.metal d}
  {S : Roll G (Line ℚ d) H.C} {g : G.Rep C.Obj}
  {v : G.Rep (A.sec m).C.Obj} {w : v.post F.h ≅ g}
  {x : Light.Frame j (R.post Y.up) v} {y : Light.Frame k (S.post Y.up) g}

lemma paid_lamp (h : Y.Tails)
    (e : S.Match R)
    (p : LampSquare w x (y.usingMatch (e.post Y.up))) (i t) (u : R.live i t) :
    Spots ⟨acFunctor F.h,acIso (Graph.Rep.isoAt w i)⟩
      (paidCell Y j t) (paidCell Y k t)
      (stampCash h x i t u) (stampCash h y i t (e.live u))
      (isoA (e.iso i t u)).symm := by
  have s : Sees (F := F.h) (Graph.Rep.isoAt w i) (strip j t) (strip k t)
      (x.iso i t u) (y.iso i t (e.live u)) ((e.post Y.up).iso i t u).symm :=
    ⟨p.line t,p.line_sq i t u⟩
  exact (s.spots.post Y.H0).adjust _ _
    (h.settle.natural (isoA (e.iso i t u)).inv)

end

namespace Currency
variable {y : Y.Tails} {z : Z.Tails} {V : AF H.C J.C}
variable (c : Currency y z V)
variable {l : Light C Y.metal d} {g : G.Rep C.Obj}

omit [Stable C] in
abbrev forward (x : Light.Frame l (R.post Y.up) g) :
    Light.Frame (Light.post l c.post) ((R.post (us V)).post Z.up) g :=
  (x.fpost c.post).usingMatch (R.matchPost c.up)

def viaCell (l : Light C Y.metal d) (t) :
    AI (cell (Light.post l c.post) t)
      ((cell l t).seq (acFunctor c.post.h)) :=
  aiso (F := strip (Light.post l c.post) t)
    (G := strip l t ⋙ c.post.h) (Light.tracePost ..)

def past (l : Light C Y.metal d) (t) :
    AI ((paidCell Y l t).seq V) (paidCell Z (Light.post l c.post) t) :=
  (c.h.pre (cell l t)).trans (((c.viaCell l t).symm).post Z.H0)

private lemma cashier (p : Y.metal.C.triCat.ac) (q : Z.metal.C.triCat.ac)
    (s : IsoA q (acFunctor c.post.h p)) (a : H.C) (d : IsoA p (Y.rise a)) :
    ((c.h.app p).hom ≫ₐ Z.H0.map s.inv) ≫ₐ
      Z.H0.map ((s.hom ≫ₐ (acFunctor c.post.h).map d.hom) ≫ₐ
        (acIso (c.up.app a)).hom) ≫ₐ (z.settle.app (V a)).hom =
    V.map (Y.H0.map d.hom ≫ₐ (y.settle.app a).hom) := by
  erw [Mor.seq_assoc,← Mor.seq_assoc (Z.H0.map s.inv), ← Z.H0.map_seq,
    Mor.seq_assoc s.hom,IsoA.inv_hom_seq,Z.H0.map_seq,Mor.seq_assoc,
    ← Mor.seq_assoc]
  have t := c.h.natural d.hom
  rw [AF.seq_map,AF.seq_map] at t
  erw [← t,Mor.seq_assoc,c.settle,← V.map_seq]

lemma tag (x : Light.Frame l (R.post Y.up) g) (i t) (u : R.live i t) :
    Tagged (C.triCat.pack (g.obj i))
      ((paidCell Y l t).seq V) (V.iso (stampCash y x i t u))
      (paidCell Z (Light.post l c.post) t) (stampCash z (c.forward x) i t u) :=
  ⟨c.past l t,c.cashier _ _ ((c.viaCell l t).app (g.obj i))
    (R.obj i t) (acIso (x.iso i t u))⟩

end Currency

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

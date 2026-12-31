module

public import OAI.NumberTheory.Langlands.LatticeModifications.Raft
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Admission
public import OAI.NumberTheory.Langlands.DG.DMapH
public import OAI.NumberTheory.Langlands.DG.QuiverRep
public import OAI.NumberTheory.Langlands.Lee

/-! # Docking -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show

open DG _root_.CategoryTheory Filter Supply Bench Thread PIT Lab

variable {I : Type} {S : Theme I} {U : UFrame I}
  {x : S.Show U} {c : Seal.Mode} {m n : S.Records} {F G : Face}
  {v : Skiff I Idle}

theorem Includes.trim (h : x.Includes F m G n)
    (a : v.Trim (x.hedge m F)) : v.Trim (x.hedge n G) := by
  exact v.trim (h.grown (a.with F.plainHead.eff (0 : _)).1.property)

abbrev helm (c : Seal.Mode) (o : (x.hedge m F).Open) (a : v.Trim (x.hedge m F)) :=
  a.la o ((x.scene F m).gen c)

namespace Includes

variable (h : x.Includes F m G n)
  (o : (x.hedge m F).Open) (p : (x.hedge n G).Open)
  (a : v.Trim (x.hedge m F))

theorem row_same {X Y : (x.hedge m F).thread}
    (f : Arr X Y) (hf : Supported (x.hedge m F).region f) :
    Shoot.Same U
      (((x.hedge n G).grove.shoot G.plainHead.eff)
        ((h.seeds F.plainHead.eff).map (a.row F.plainHead.eff o X Y f hf)))
      (((x.hedge n G).grove.shoot G.plainHead.eff)
        ((h.trim a).row G.plainHead.eff p X Y f hf)) :=
  h.covers.mono fun i r =>
    (Car.Twin.ofEq
      (x := (v.grain (N := (x.machine m).N) X.1).atom i)
      (y := (v.grain (N := (x.machine m).N) Y.1).atom i)
      ((x.machine m).bench i).A r rfl (f i)).clone_eq

/-- The raw landing isomorphism type (inhabited by Admission.gen). -/
abbrev Bill (c : Seal.Mode) :=
  ((x.scene F m).gen c).post (x.next c F m G n).h ≅
    ((x.scene G n).gen c).pre (h.seeds F.plainHead.eff)

/-- Regional isomorphism obtained by restricting a given raw landing
isomorphism to an arbitrary given skiff, available with Rivet at the
target. Its components are definitionally the original components. -/
def board (β : h.Bill c) (riv : Rivet ((x.scene G n).gen c)) :
    (helm c o a).post (x.next c F m G n).h ≅ helm c p (h.trim a) := by
  refine Graph.Rep.isoMk (fun X => Graph.Rep.isoAt β (a.with F.plainHead.eff X)) ?_
  rintro X Y ⟨f, hf⟩
  refine (β.hom.naturality (a.row F.plainHead.eff o X Y f hf)).trans ?_
  exact congrArg (_ ≫ ·) (riv.same (h.row_same o p a f hf))

end Includes
end OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show

/-! # Changing tack by inverting an equivalence -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory

open DG

namespace Tack

section
variable {G : Graph} {C D : Type*} [Category* C] [Category* D]
  (F : C ⥤ D) [F.Full] [F.Faithful] {X Y : G.Rep C}

def lift (e : X.post F ≅ Y.post F) : X ≅ Y :=
  Graph.Rep.isoMk
    (fun i => F.preimageIso (Graph.Rep.isoAt e i))
    (by
      intro i j a
      apply F.map_injective
      simp only [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage]
      exact e.hom.naturality a)

@[simp] theorem map_lift (e : X.post F ≅ Y.post F) (i) :
    F.map ((lift F e).hom.app i) = e.hom.app i :=
  F.map_preimage (e.hom.app i)

end
variable {A B C : DGCat.{0}} {G : Graph}
  {X : G.Rep A.Obj} {Y : G.Rep B.Obj}
  {l : A ⟶ C} {r : B ⟶ C} [IsIso r] {d : A ⟶ B}

/-- Choose linear identification of d then right, with left. -/
def spin (h : d ≫ r = l) : d.h ⋙ r.h ≅ l.h :=
  (d.hComp r).symm ≪≫ eqToIso (congrArg DMap.h h)

variable (p : d.h ⋙ r.h ≅ l.h)
  (e : X.post l.h ≅ Y.post r.h)

def swing : X.post d.h ≅ Y :=
  lift r.h (X.postIso p ≪≫ e)

theorem square (i) :
    r.h.map ((swing p e).hom.app i) = p.hom.app (X.obj i) ≫ e.hom.app i :=
  map_lift (X := X.post d.h) (Y := Y) r.h (X.postIso p ≪≫ e) i

end Tack
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

/-! # Regional transport on a bare step -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory DG Lab PIT Supply Bench ArithmeticShtukas.Caravel

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I : Type} {S : Theme I}

namespace Years
variable (x : Years K S) (U : UFrame I) (c : Seal.Mode)
  (F : Face) (m n t : S.Records)

structure Landing where
  includes : (x.stage U).Includes F m F n
  bill : includes.Bill c

variable {x U c F m n}
variable {v w : Skiff I Idle} {r : Thread.Coast x.waters}

namespace Landing
variable (g : x.Landing U c F m n) (a : x.Leeward U F m v)

include g a
theorem trim : x.Leeward U F n v := g.includes.trim a

abbrev ticket (h : x.Windward U F n c) (s : x.Sounding U r) :
    (a.littoral c s).post (x.next U c F m F n).h ≅ (g.trim a).littoral c s :=
  Graph.Rep.isoPre (g.includes.board (portOpen ..) (portOpen ..) a g.bill h) s.incl

end Landing

variable (x U c F m n)

structure Tiller (d : (x.venue U c F m).C ⟶ (x.venue U c F n).C) where
  left : x.Landing U c F m t
  right : x.Landing U c F n t
  iso : IsIso (x.next U c F n F t)
  spin : d.h ⋙ (x.next U c F n F t).h ≅ (x.next U c F m F t).h

namespace Tiller
variable {x U c F m n t} {d : (x.venue U c F m).C ⟶ (x.venue U c F n).C}
  (T : x.Tiller U c F m n t d)
  (h : x.Windward U F t c)
  (a : x.Leeward U F m v) (b : x.Leeward U F n w) (s : x.Sounding U r)

abbrev Ferry :=
  (T.left.trim a).littoral c s ≅ (T.right.trim b).littoral c s

variable (g : T.Ferry a b s)

abbrev cross :=
  (T.left.ticket a h s) ≪≫ g ≪≫ (T.right.ticket b h s).symm

/-- Take the tiling step, ferrying across to a different skiff. -/
def sail : (a.littoral c s).post d.h ≅ b.littoral c s :=
  have := T.iso
  Tack.swing T.spin (T.cross h a b s g)

theorem square (X) :
    (x.next U c F n F t).h.map ((T.sail h a b s g).hom.app X) =
      T.spin.hom.app ((a.littoral c s).obj X) ≫ (T.cross h a b s g).hom.app X := by
  have := T.iso
  exact Tack.square T.spin (T.cross h a b s g) _

end Tiller
end Years
end OAI.NumberTheory.Langlands.LatticeModifications.Emission

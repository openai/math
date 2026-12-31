module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Kite
import OAI.NumberTheory.Langlands.DG.PostH

/-!
# Reading a rack through-price
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe Cache
variable {M : Type} {X Y : Dial} {d : ℕ}

section
variable {C D E : DGCat.{0}} (r : Nick M C D) (v : C.Obj)

def postEval (F : Enh D E) :
    (r.post F).eval v ≅ (r.eval v).map F.h :=
  Row.isoMk (Iso.refl _) (Iso.refl _) (fun w => by
    rw [Iso.refl_hom,Iso.refl_hom,Category.id_comp,Category.comp_id]
    exact atV_post_enh F (r.cash w) v)

def postStrictEval (F : Strict D E) :
    (r.post F.enh).eval v ≅ (r.eval v).map F.h :=
  postEval .. ≪≫ Row.moveIso _ (eqToIso F.enh_h)

end


def twiceMove {C D E : Type} [Category.{0} C] [Category.{0} D] [Category.{0} E]
    (r : Row M C) {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E}
    (i : F ⋙ G ≅ H) : (r.map F).map G ≅ r.map H :=
  r.moveIso i

namespace Kite
variable [RoofLaw] (k : Kite M X Y) (p : k.x.Rod d)

def lineEval (v : X.C.Obj) :
    (k.line p).eval v ≅ (k.rack.S.eval v).map (p.arm.pre Y.C).h :=
  postStrictEval ..


def tapFunctor (s : ℚ) :
    (p.arm.pre Y.C).h ⋙ tap d Y.C s ≅ (k.u.atPacket Y.C (k.x.wave p s)).h := by
  have h : (vert Y.C (Probe.corner (one d) (pt s))).comp (p.arm.pre Y.C) =
      k.u.atPacket Y.C (k.x.wave p s) := by
    have := congrArg (fun a => vert Y.C (K := k.u.T.bar) a) (p.arm_ob (pt s))
    refine Eq.trans ?_ this
    exact p.arm.barMap.vert_pull Y.C _
  rw [← h,Strict.comp_h]

def tapRow (s : ℚ) (v : X.C.Obj) :
    ((k.line p).eval v).map (tap d Y.C s) ≅
      (k.rack.SAt (k.x.wave p s)).eval v :=
  Row.mapIso (k.lineEval p v) _ ≪≫
    twiceMove (k.rack.S.eval v) (k.tapFunctor p s) ≪≫
    (postStrictEval k.rack.S v _).symm

end Kite


def readJoint
    {X Y C D : DGCat.{0}}
    {r : Nick M X Y} {s : Nick M X D}
    (F : Enh Y C) (G : Enh D C) (v : X.Obj)
    (i : r.post F ≅ s.post G) :
    (r.eval v).map F.h ≅ (s.eval v).map G.h :=
  (postEval r v F).symm ≪≫ Row.mapIso i (vert C v).h ≪≫ postEval s v G

def bothMove {C D E N : Type} [Category.{0} C] [Category.{0} D]
    [Category.{0} E] [Category.{0} N] (r : Row M C)
    {F : C ⥤ D} {G : D ⥤ N} {A : C ⥤ E} {B : E ⥤ N}
    (i : F ⋙ G ≅ A ⋙ B) : (r.map F).map G ≅ (r.map A).map B :=
  r.moveIso i

def pivotIso {A B : DGCat.{0}} (f : A ⟶ B)
    {K L : Shape} (j : K.Hom L) :
    (j.pull A).h ⋙ (f.diag K).h ≅
      (f.rep.post L).h ⋙ (j.pull B).h :=
  Functor.isoWhiskerRight (j.pull A).hArr.symm _ ≪≫
    (DMap.hComp ..).symm ≪≫ eqToIso (congrArg DMap.h (DMap.diag_pull ..).symm) ≪≫
    DMap.hComp .. ≪≫
    Functor.isoWhiskerLeft _ (j.pull B).hArr ≪≫
    Functor.isoWhiskerRight (DMap.hMk _) _

namespace Kite
variable [RoofLaw] (k : Kite M X Y) (p : k.x.Rod d)

def lineSwap (b : k.v.Packet) (v : X.C.Obj) :
    ((k.line p).eval v).map (pipe d (k.y.play b)).h ≅
    ((k.rack.S.eval v).map ((k.y.play b).rep.post _).h).map (p.arm.pre k.C).h :=
  Row.mapIso (k.lineEval p v) _ ≪≫
    bothMove (k.rack.S.eval v) (pivotIso (k.y.play b) p.arm.barMap)


variable {k} {s : ℚ} {b : k.v.Packet}

def Sync.iso (h : k.Sync s b) (v) :
    ((k.rack.T b).eval v).map k.x.glance.h ≅
    (k.rack.S.eval v).map ((k.y.play b).rep.post _).h :=
  readJoint (r := k.rack.T b) (s := k.rack.S)
    k.x.glance.rep ((k.y.play b).rep.post _) v h.2.some

def Sync.isoLine (h : k.Sync s b) (v) :
    ((k.rack.T b).eval v).map (k.x.sonar k.drum p).see.h ≅
    ((k.line p).eval v).map (pipe d (k.y.play b)).h :=
  (twiceMove ((k.rack.T b).eval v) (F := k.x.glance.h)
    (G := (p.arm.pre k.C).h)
    ((DMap.hComp ..) ≪≫ Functor.isoWhiskerLeft _ (Strict.hArr _)).symm).symm ≪≫
    Row.mapIso (h.iso v) _ ≪≫
    (k.lineSwap p b v).symm

end Kite
end OAI.NumberTheory.Langlands.LatticeModifications.Sweep

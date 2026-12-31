module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mint.Tails
public import OAI.NumberTheory.Langlands.LatticeModifications.Correct
public import OAI.NumberTheory.Langlands.DG.DGPlay
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Packet readings of a studio

Uses zeroth cohomology to read off the roll through any frame.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Studio
open _root_.CategoryTheory DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {ι : Type}

structure Gauge (U : Studio ι) (L : Lab ι) (m : Seal.Mode) (K : Heart) where
  view : AF U.heart.C K.C
  Y : Mint K

namespace Gauge

variable {U : Studio ι} {L : Lab ι} {m : Seal.Mode} {K : Heart}
  (g : U.Gauge L m K)

local notation "X" => Scene.gen (U.stage L) m
local notation "C" => Lab.Venue.C (Scene.sec (U.stage L) m)

abbrev ink := g.Y.withView g.view

abbrev look := U.look g.ink L m

abbrev Chart :=
  (U.roll.post g.ink.up).Frame (((X).post g.look.h).post (U.test.observe _))

abbrev atEye (p : U.test.Packet) : (C).Obj ⥤ g.Y.metal.C.Obj :=
  g.look.h ⋙ (U.test.atPacket _ p).h

@[instance_reducible]
def Γ (p : U.test.Packet) : AF (C).triCat.ac K.C :=
  (acFunctor (g.atEye p)).seq g.Y.H0

variable {p q : U.test.Packet}

abbrev via (o : (C).Obj) (u : p ⟶ q) :=
  ((U.test.observe _).obj (g.look.h.obj o)).map u


def beam (u : p ⟶ q) : AT (g.Γ p) (g.Γ q) where
  app o := g.Y.H0.map (g.via o u)
  natural {o t} f := by
    change g.Y.H0.map _ ≫ₐ _ = _ ≫ₐ g.Y.H0.map _
    erw [← AF.map_seq, ← AF.map_seq]
    exact congrArg g.Y.H0.map
      (((U.test.observe _).map (g.look.h.map f)).naturality u).symm

structure Ready where
  tails : g.Y.Tails
  chart : g.Chart

namespace Ready

variable {g} (r : g.Ready)

def step (x p) (h : U.roll.live x p) :
    (g.atEye p).obj ((X).obj x) ≅ g.ink.up.obj (U.roll.obj x p) :=
  (r.chart.vertex x).iso p h

def snap (x p) (h : U.roll.live x p) :
    IsoA (g.Γ p ((X).obj x)) (g.view (U.roll.obj x p)) :=
  (g.Y.H0.iso (acIso (r.step x p h))).trans (r.tails.settle.app _)

private lemma move {x y} (hp hq)
    (a : (g.atEye p).obj ((X).obj x) ⟶ (g.atEye q).obj ((X).obj y))
    (f : Mor (U.roll.obj x p) (U.roll.obj y q))
    (e : a ≫ (r.step y q hq).hom = (r.step x p hp).hom ≫ g.ink.up.map f) :
    g.Y.H0.map a ≫ₐ (r.snap y q hq).hom =
      (r.snap x p hp).hom ≫ₐ g.view.map f := by
  have e' : a ≫ₐ (r.step y q hq).hom =
      (r.step x p hp).hom ≫ₐ g.Y.rise.map (g.view.map f) := e
  change _ ≫ₐ g.Y.H0.map _ ≫ₐ _ = (_ ≫ₐ _) ≫ₐ _
  erw [← raₐ% AF.map_seq,e',AF.map_seq,Mor.seq_assoc,Mor.seq_assoc]
  exact congrArg (g.Y.H0.map (r.step x p hp).hom ≫ₐ ·) (r.tails.settle.natural (g.view.map f))

lemma edge {x y} (e : U.seed.edge x y) (p hx hy) :
    (g.Γ p).map ((X).map e) ≫ₐ (r.snap y p hy).hom =
      (r.snap x p hx).hom ≫ₐ g.view.map (U.roll.stroke e p) :=
  move r hx hy _ _ (r.chart.naturality e p hx hy)

lemma beam (x) (u : p ⟶ q) (hp hq) :
    (g.beam u).app _ ≫ₐ (r.snap x q hq).hom =
      (r.snap x p hp).hom ≫ₐ g.view.map (U.roll.map x u) :=
  move r hp hq _ _ ((r.chart.vertex x).naturality u hp hq)

end Ready
end Gauge
end OAI.NumberTheory.Langlands.LatticeModifications.Studio


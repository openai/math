module

public import OAI.NumberTheory.Langlands.LatticeModifications.Correct
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Launchpad
public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Tilt.Steer

/-! # Pulse windup -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications

open Chord DG _root_.CategoryTheory

-- Control projection costs
set_option backward.isDefEq.lazyProjDelta false

namespace Test

variable {ι : Type} {S : Test ι} (p : S.Pulse)

def Pulse.wheel : Tilt.Wheel S.Packet where
  wind t := (p.push t).move.f
  veer := p.seg

namespace Launchpad

variable (l : S.Launchpad) {C : DGCat.{0}}

def see (m : S.Push) (x : Enh S.T C) :
    S.gen ⋙ (x.comp m.core.T).h ≅ m.move.f ⋙ S.gen ⋙ x.h :=
  NatIso.ofComponents (fun i => x.h.mapIso ((l.gen m).app i)) (by
    intro i j f
    change (x.comp m.core.T).h.map _ ≫ _ = _
    rw [x.comp_h_map]
    have e := congrArg x.h.map ((l.gen m).hom.naturality f)
    rw [x.h.map_comp,x.h.map_comp] at e
    exact e)

theorem see_nat (m : S.Push) {x y : Enh S.T C} (f : x ⟶ y) (i) :
    atV ((m.core.T.pre C).enh.h.map f) (S.gen.obj i) ≫ (l.see m y).hom.app i =
      (l.see m x).hom.app i ≫ atV f (S.gen.obj (m.move.f.obj i)) := by
  rw [Strict.enh_h_map,atV_pre]
  exact (atV_nat f ((l.gen m).hom.app i)).symm

variable [PushLaw]

theorem see_map {m n : S.Push} (α : m.move.f ⟶ n.move.f) (x : Enh S.T C) (i) :
    atV (atV ((S.answer C).map (l.map (m := m) (n := n) α)) x)
      (S.gen.obj i) ≫ (l.see n x).hom.app i =
      (l.see m x).hom.app i ≫ (S.gen ⋙ x.h).map (α.app i) := by
  rw [(PushLaw.reply S C).onV,atV_postMap]
  have e := congrArg x.h.map (l.app (m := m) (n := n) α i)
  have e' := (x.h.map_comp _ _).symm.trans (e.trans (x.h.map_comp _ _))
  exact e'

def winds (M : Metal) {G : Graph} (x : G.Rep (S.Rep M.C).Obj) :
    p.wheel.Winds (x.post (S.portrait M).view)
      (((p.flight l M.C).streak.on x).post (S.portrait M).view) where
  iso t v := l.see (p.push t) (x.obj v)
  nat t {_ _} e i := l.see_nat (p.push t) (x.map e) i
  seg s v i := l.see_map (m := p.push s.l) (n := p.push s.r) (p.seg s) (x.obj v) i

end Launchpad
end Test
end OAI.NumberTheory.Langlands.LatticeModifications

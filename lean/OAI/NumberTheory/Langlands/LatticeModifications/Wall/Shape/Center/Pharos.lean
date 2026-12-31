module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Manifest
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cloak.KiteSignal
public import OAI.NumberTheory.Langlands.AG.Optic
public import OAI.NumberTheory.Langlands.AG.Canopy.Horn

/-! # Cutting through to an optic -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}

open GD Pennon

variable {T : Trait S} {n : ℕ+} {l : ℕ}
    {M : Model (Layer.plain S l) T} {B : Cloak M n}
    {ι : Type} [Finite ι] {A : R.Alg}

abbrev mark (c : S.Center) (h : S.Fits 1 l) :=
  (c.a.heading R.p R.k).pull (S.run h ≫ c.landing)

structure Pharos (c : S.Center) (h : S.Fits 1 l) (I : B.Hinge) (ι : Type) [Finite ι] where
  src : IsOpenMap (ptMap M.special.gd.src)
  red : Reduced M.special.space
  arr_red : Reduced M.special.gd.arr
  f : (mast (S.atlas l) ι).Sec
  z : Cloak.Signal I f
  r : Optic f (c.mark h)
  card : Nat.card ι = c.a.dim

namespace Pharos
variable {c : S.Center} {h : S.Fits 1 l} {I : B.Hinge}
    (g : c.Pharos h I ι)


abbrev dart := g.z.dart g.src

variable (w : c.Breeze)
abbrev rawWind (w : c.Breeze) (h : S.Fits 1 l) :=
  (w.pull (S.runMap h)).w.eqc

variable {X : Space R.k} {G : GD X} {a : X ⟶ M.special.space}
    {b : X ⟶ S.atlas l} (α : G.Map M.special.gd a) (β : G.Map (S.gd l) b)
    (sq : α.arr ≫ M.special.baseMap.arr = β.arr)
    (e : a ≫ M.special.base = b)


def eastLeg (sq : α.arr ≫ M.special.baseMap.arr = β.arr) :
    (B.coverCharge.pull α).beam ⟶ (EQC.pull β).obj (rawWind w h) where
  hom := (QC.pull a).map g.z.d.east ≫ (QC.pull b).map g.r.put
  app_act {_ _ _ t} edge u :=
    g.r.leg (M := rawWind w h) g.dart g.arr_red
      ((c.a.sextant_bundle R.p R.k).pull (S.run h ≫ c.landing))
      (w.pull (S.runMap h)).heading
      (edge.push β) (edge.push α) (congrArg (·.app t) sq) u

def both (sq : α.arr ≫ M.special.baseMap.arr = β.arr) :
    (B.coverCharge.pull α).beam ⟶ (EQC.pull β).obj (rawWind w h).withOne where
  hom := QC.pair (g.eastLeg w α β sq).hom ((QC.pull a).map g.z.d.north)
  app_act edge u := Prod.ext ((g.eastLeg w α β sq).app_act edge u) (g.z.north (edge.push α) u)


include e in
lemma both_split : QC.SplitIncl (g.both w α β sq).hom :=
  fun _ x => g.z.d.horn (a.app x) (g.r.put.appL (b.app x)) (g.r.get.appL (b.app x))
    (g.r.follow g.dart g.red _ _ (congrArg (·.app x) e))

def pass : PennonPass (rawWind w h).withOne M.special.baseMap B.coverCharge.L where
  v := g.both w (GD.refl _) M.special.baseMap rfl
  split := g.both_split w (GD.refl _) M.special.baseMap rfl rfl

lemma rejoin (Z : Lug S l) {a : Z.space ⟶ M.special.space}
    (ha : Z.act.Equivariant M.special.act a)
    (e : a ≫ M.special.base = Z.map) :
    ha.map.arr ≫ M.special.baseMap.arr = Z.gdMap.arr :=
  hom_ext fun _ t => Reframe.Arrow.ext (congrArg (·.app t.src) e) (Actor.lower_lower ..)

def strict : strictGuest w h B where
  v := g.eastLeg w B.s_equivariant.map B.S.gdMap (rejoin _ B.s_equivariant B.s_base)
  split _ x := g.z.d.straight (B.s.app x) (g.r.put.appL (B.S.map.app x))
    (g.r.get.appL _) (g.r.follow g.dart g.red _ _ (congrArg (·.app x) B.s_base)) (g.z.strict x)

def bubble : bubbleGuest w h B where
  v := g.both w B.q_equivariant.map B.Q.gdMap (rejoin _ B.q_equivariant B.q_base)
  split := g.both_split w B.q_equivariant.map B.Q.gdMap (rejoin _ B.q_equivariant B.q_base) B.q_base


lemma paid (x : B.S.space A) :
    (g.strict w).v.hom.app x ((fee B).stamp.sec.eval x) =
      ((c.a.heading R.p R.k).pull (B.S.map ≫ S.run h ≫ c.landing)).eval x := by
  have e := g.z.paid (B.s.app x)
  rw [← comp_app,B.s_base] at e
  exact (congrArg (g.r.put.app (B.S.map.app x)) e).trans (congrArg (·.eval (B.S.map.app x)) g.r.sends)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Pharos

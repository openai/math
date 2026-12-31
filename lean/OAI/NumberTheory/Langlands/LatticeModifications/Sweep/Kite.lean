module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Taut
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Tuner
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Rack
public import OAI.NumberTheory.Langlands.DG.UnderlyingFunctor

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe Cache

structure Kite (M : Type) (X Y : Dial) where
  ι : Type
  κ : Type
  u : Test ι
  v : Test κ
  C : DGCat.{0}
  [stable : Stable C]
  drum : Drum C
  x : Tuner X u C
  y : Tuner Y v C
  rack : Rack M X.C Y.C u v

attribute [instance] Kite.stable


def Drum.shell [PricingAPI] {C : DGCat.{0}} [Stable C]
    (p : Drum C) (d : ℕ) : Dial where
  C := axle d C
  price := p.sound d

namespace Kite

variable {M : Type} {X Y : Dial} (k : Kite M X Y)

structure Ready (d : ℕ) : Prop where
  x : k.x.Reads d k.drum
  y : k.y.Reads d k.drum

def Sync (y : ℚ) (b : k.v.Packet) :=
  k.y.Tuned b y ∧ k.rack.Sync k.x.glance k.y.glance b

abbrev push (b : k.v.Packet) (w : M) :
    (k.rack.T b).src.h ⟶ (k.rack.T b).tgt.h :=
  (underlying _ _).map ((k.rack.T b).cash w)

variable [RoofLaw] {d : ℕ}

abbrev line (p : k.x.Rod d) := k.rack.SOn p.arm

abbrev fixY (p : k.x.Rod d) (b : k.v.Packet) :=
  (k.line p).tgt.h ⋙ (pipe d (k.y.play b)).h


variable [PricingAPI]

/-- Fare deadline on each axis. Static Y fare is tested through S,
so available even beyond the range of T. -/
structure Flies (d : ℕ) (m : Meter) (t : ℚ) (a r : ℝ) : Prop where
  motion {b x} : k.x.Tuned b x →
    m.Clutches X Y (k.rack.SAt b).tgt.h.obj a ((x:ℝ)-t) r
  static (p : k.x.Rod d) {b y} : k.y.Tuned b y →
    m.Clutches X (k.drum.shell d) (k.fixY p b).obj a ((y:ℝ)-t) r

/-- Gate deadline, at an appointed y only. -/
def Covers (B : Bulletin) (home : ℚ → Set X.C.Obj)
    (w : M) (t y : ℚ) (a ξ r : ℝ) : Prop :=
  ∀ b, k.Sync y b → B.Quote home (k.push b w) a ((y:ℝ)-t) ξ r

/-- The induced bare cable, given user choices of static packet,
X pencil, and the mask for gate coverage. -/
def cable (p : k.x.Rod d) (b : k.v.Packet) (w : M)
    (t y : ℚ) (a r : ℝ) : Cable d X Y where
  T := (k.rack.T b).src.h
  U := (k.rack.T b).tgt.h
  α := k.push b w
  A := (k.line p).src.h.obj
  B := (k.line p).tgt.h.obj
  β := atV ((k.line p).cash w)
  t := t
  y := y
  a := a
  r := r

end Kite
end OAI.NumberTheory.Langlands.LatticeModifications.Sweep

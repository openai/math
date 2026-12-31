module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Boiler

/-!
# Multi-root interface

As in the boiler-room upgrade; separate low module so producers and consumers
do not need each other.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Multi

open Oasis
open Stereo Almanac Supply Cuisine Tide PIT Anchor Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {G : Foundry B S} {s : G.Shop}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}

/-- Era-level hall test. -/
def Stairs (D : Daylight S) (R : Rig s o l) (g : Dial l a) (range : Set (l.RootDay a)) :=
  ∀ {I : Type} {U : UFrame I} {x : Slab o l a U},
    x.Licensed D R.ask g → ∀ {k k'}, x.Orders g k → x.Orders g k' → k.fare = k'.fare →
      ∀ {W : I → ℝ}, Running U W →
        Level range FareRat U (x.book o g k) (x.book o g k') W

/-- Required from Crest (static investment plus upstairs upgrade). -/
def Upgrade (D : Daylight S) (R : Rig s o l) (g : Dial l a) (range : Set (l.RootDay a)) :=
  Stairs D R g range →
    ∀ {I : Type} {U : UFrame I} {x : Slab o l a U},
      x.Licensed D R.ask g → ∀ {k}, x.Orders g k →
        Paid range FareRat U (x.book o g k) (g.price x.t k.fare)

end OAI.NumberTheory.Langlands.LatticeModifications.Multi

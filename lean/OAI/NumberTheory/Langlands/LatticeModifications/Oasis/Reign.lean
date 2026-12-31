module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Boiler

/-!
# Actual-era usage API

* `EngineRoom`: can procure a steam charge at every running well
  (also needs ability to haul).
* `Reign`: era dials funded plus engine room.
* `Boilers.Bylaw`: results at each width with **any** steam charge.
  In particular at growing widths we get both cuisine and stereo at
  one recipe in the high-width cone.

No assertions here about renewal or compatibility under resampling.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oasis

open Stereo Almanac Supply Cuisine Tide PIT Anchor Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {G : Foundry B S} {s : G.Shop}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {I : Type} {U : UFrame I}
  {D : Daylight S} {R : Rig s o l} {x : Slab o l a U} {g : Dial l a} {W : I → ℝ}

/-- Annual era room. -/
def EngineRoom (D : Daylight S) (R : Rig s o l) (g : Dial l a) :=
  ∀ {I : Type} {U : UFrame I} {x : Slab o l a U} {W : I → ℝ},
    x.Licensed D R.ask g → Running U W → BoilerRoom R x g W

/-- Era crowning regime. -/
structure Reign (D : Daylight S) (R : Rig s o l) (g : Dial l a) : Prop where
  gate : Gate D R g
  engine : EngineRoom D R g
  crown {I : Type} {U : UFrame I} {x : Slab o l a U} {k} :
    x.Licensed D R.ask g → x.Orders g k →
      (x.book o g k).Crown U g.n (g.price x.t k.fare)
  quorum {I : Type} {U : UFrame I} {x : Slab o l a U} {k} {W : I → ℝ} :
    x.Licensed D R.ask g → x.Orders g k → Running U W →
      Quorum U (x.book o g k) W

local notation "K" => R.career x g W
local notation "M" => R.auto x g W
local notation "p" => R.fire x g W
local notation "tkt" => g.b.Invoice (venues x.T)


namespace Boilers

variable [U.CI] (w : Boilers R x g W)

structure Bylaw : Prop where
  steam : w.Steam (fun d => d.Valid U)
  floor {k b y m c} : x.Orders g k → Swell M (K).st k.fare b y m c →
    Counter U (x.book o g k) W c (w.wrap.k k.fare b)
  shifts : Async (K).st g.pair w.recipe g.High
  shows : (K).Shows x.T g.b (R.movies x g W) g.High (g.price x.t) w.draft
  earns : Tendsto W U.f atTop →
    Recipe.Good (K).st w.recipe g.High (fun q => budget (g.price x.t q))
  engages : Tendsto W U.f atTop →
    (K).Engages x.T g.b (R.movies x g W) g.High (g.price x.t) w.draft

end Boilers

end OAI.NumberTheory.Langlands.LatticeModifications.Oasis

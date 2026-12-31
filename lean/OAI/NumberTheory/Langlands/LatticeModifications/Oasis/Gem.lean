module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Kettle
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.RubyChart
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Radian.Cooked

/-!
# The twin ruby chart as a boiler

Chart data at this level: one ruby chart on each axis.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oasis

open Stereo Almanac Supply Cuisine Tide PIT Anchor Filter _root_.Topology
open ArithmeticShtukas.UV
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {G : Foundry B S} {s : G.Shop}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {I : Type} {U : UFrame I}
  {D : Daylight S} {R : Rig s o l} {x : Slab o l a U} {g : Dial l a} {W : I → ℝ}


namespace Dial

variable {p : Nat.Primes} {l : S.Scope p} (g : Dial l a)

abbrev bayX : Bay g.pair.fx := ⟨g.left,g.hi * g.j⟩
abbrev bayY : Bay g.pair.fy := ⟨g.right,g.hi * g.j⟩

abbrev rubyX {v} (d : g.b.Invoice v) : Ruby (I := I) v g.pair.x :=
  ⟨d.left,d.q.1⟩
abbrev rubyY {v} (d : g.b.Invoice v) : Ruby (I := I) v g.pair.y :=
  ⟨d.right,d.q.2⟩

end Dial

/-- Chart ignores eventual modifications of the center. -/
def Smooth {j} (m : Chart R.plate x W j) : Prop :=
  ∀ d e, d.q = e.q → d.f.blot = e.f.blot →
    (∀ᶠ i in U.f, d.f.center i = e.f.center i) → m d = m e

structure Gem (R : Rig s o l) (x : Slab o l a U) (g : Dial l a) (W : I → ℝ) where
  left : Chart R.plate x W g.pair.x
  right : Chart R.plate x W g.pair.y

namespace Gem

variable (m : Gem R x g W)

abbrev kettle : Kettle R x g W where
  left d := (m.left (g.rubyX d)).portion U x.m
  right d := (m.right (g.rubyY d)).portion U x.m

abbrev boilers := m.kettle.boilers

structure Valid : Prop where
  left : Chart.Valid R.tag g g.bayX m.left
  right : Chart.Valid R.tag g g.bayY m.right
  smoothL : Smooth m.left
  smoothR : Smooth m.right

end Gem
end OAI.NumberTheory.Langlands.LatticeModifications.Oasis

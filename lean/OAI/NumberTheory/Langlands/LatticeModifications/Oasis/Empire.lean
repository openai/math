module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Reign
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Gem
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Garnish

/-!
# Era-gem ABI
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



/-- Cook every qualified coupon. -/
def CanCook (R : Rig s o l) (x : Slab o l a U) (g : Dial l a) (W : I → ℝ) : Prop :=
  ∀ {axis} (σ : Bay axis), Side g axis → σ.Sound →
    ∀ r : Radian (R.plate.film.years W),
      r.OK U x.m (R.button W) σ S.clock.totalDim →
      ∃ v, Calories (x.m.station U axis) (R.fire x g W) v ∧
        r.Cooked U x.m σ v


def Kettle.Grids (m : Kettle R x g W) :=
  let p := R.fire x g W
  ∀ d : g.b.Invoice (venues x.T), d.Valid U →
    ∀ {q A r B}, g.bayX.Wide q → g.bayY.Wide r →
      Swarm (x.m.station U g.pair.fx) q A → Swarm (x.m.station U g.pair.fy) r B →
      ∀ X Y, morsel U p X = m.left d q A → morsel U p Y = m.right d r B →
        morsel U p (rect p A B X Y) = m.boilers.wrap.k (q+r) (A.mul B) d


structure Workshop (R : Rig s o l) (x : Slab o l a U) (g : Dial l a) (W : I → ℝ) :
    Prop where
  can : CanCook R x g W
  gem : ∃ m : Gem R x g W, m.Valid
  grids {m : Gem R x g W} : m.Valid → m.kettle.Grids
  bylaw [U.CI] {m : Gem R x g W} : m.Valid → m.boilers.Bylaw


structure Empire (D : Daylight S) (R : Rig s o l) (g : Dial l a) : Prop
    extends Reign D R g where
  workshop {I : Type} {U : UFrame I} {x : Slab o l a U} {W : I → ℝ} :
    x.Licensed D R.ask g → Running U W → Workshop R x g W

end OAI.NumberTheory.Langlands.LatticeModifications.Oasis

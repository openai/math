module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Oven
public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Kindling
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Thermostat
public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Press
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Bake
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Current
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.PairWide

/-! Assembling a bonfire on the patch. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open ArithmeticIntersections Arith ArithmeticShtukas Choreo PIT Supply Cuisine Solo Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  [Reamp.{0}] [Serre.Available.{0}] {W : Palace S} {D : Daylight S}
variable {P : Stay W} {a : S.QuakeShape} {t : Terrain P.l fun _ => a}
  {g : Tune P.l a} {I : Type} {U : UFrame I} {m : (P.seat.script.theme I).Records}
  {r : Recipe U ((P.seat.years I).lamp m) (Worth.Mask S)} {d : Iris.Dealer S}
  {C : Worth.Patch S}

variable [Loom] {b : Deck U} {x y : Qty} {z : Worth.Mask S} {q cost : ℝ}
variable (press : Lease.Press W D) (k : Kindling W D d)
include press k

private theorem pg_booked (scene : P.Scene t g 1 D) (book : P.Booked t g 1 U b m r)
    (hit : Strike d t g x y z q cost) :
    PG (m.station U g.pair.face) r z {g.pair.x} {g.pair.y} x y q cost := by
  obtain ⟨pol,peak⟩ := k.peak P hit
  exact fun ha => press.returns scene (lantern _ g.pair x y z q cost)
    (holds_lantern hit.left hit.right _ _ _) peak book ha

private theorem pg_patch (scene : P.Scene t g 1 D) (bond : P.Bond t g 1 U b m r C)
    (hit : Strike d t g x y (C.crop z) q cost) :
    PG (m.station U g.pair.face) r z {g.pair.x} {g.pair.y} x y q cost := by
  rcases bond.back with ⟨rfl,book⟩|⟨_,_,curtain,cross⟩
  · exact fun ha => pg_booked press k scene book hit ha
  have awake := awash bond.sound hit.left hit.right bond.ready bond.active.switching
  apply pg_of_calendar awake curtain.booked.claim.ready curtain.hit cross
    (pair_wide bond.sound hit.left hit.right)
  exact fun ha => pg_booked press k (curtain.scene scene) curtain.booked hit ha

set_option backward.isDefEq.lazyProjDelta false in
theorem oven_press [W.Installed] [Thermostat W] (cov : d.Coverage) : OvenPress W D := by
  intro P a t g I U b m r C scene bond h
  have : U.CI := bond.ci
  have rank : (P.pulp t).RankDeck g.pair.fy b m := {
    ne := ⟨_,g.right.property⟩
    under := bond.rank.under
    ok := bond.rank.ok
    covers := fun a ha {_} hi => bond.rank.covers a ha (Finset.subset_union_right hi) }
  have cal := Thermostat.rank scene.vi rank bond.sound.good.right
  refine bake (m := m) (U := U) (C := C) (r := r) scene cov h cal ?_
  intro _ _ _ _ _ hit
  exact fun ha => pg_patch press k scene bond hit ha

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge

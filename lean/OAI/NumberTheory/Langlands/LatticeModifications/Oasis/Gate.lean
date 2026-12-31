module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.OasisRig
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Ignition
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Pavilion
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.PointLights
public import OAI.NumberTheory.Langlands.LatticeModifications.Written

/-!
# Actual installation, low API

The gate opens at any licensed Era; it takes a position on every
declared face F of the twin (FX, FY and FX ∪ FY).
Film data and the unary tag are stored in, resp. induced by, Rig.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oasis

open Stereo Almanac Supply Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {G : Foundry B S} {s : G.Shop}
  [GenericKit.{0}] {o : Outpost B}
  {l : S.Scope o.p} {a : S.QuakeShape}
  {I : Type} {U : UFrame I}

variable [VelocityKit.{0}] [Serre.Available.{0}]

open Cuisine.Tide

abbrev Rig.tag (R : Rig s o l) : KH.Tag o R.plate :=
  fun r W A p =>
    let z := R.sight r W A G.battery
    z.faint (z.seal p)

/-- Denomination of an annual Sight troop.
The cuisine coefficient agrees once the year rank is calibrated. -/
def Billable (K : Career s U (fun _ => o.sys)) (t : Buoy I B.N.op) (c : ℝ) : Prop :=
  Tendsto (fun i => G.rank (t.aux i) * K.st.unit t.mark i) U.f (𝓝 c)

abbrev Side {p : Nat.Primes} {l : S.Scope p} (g : Dial l a) (f : Face) :=
  f = g.pair.face ∨ f = g.pair.fx ∨ f = g.pair.fy

abbrev Running (U : UFrame I) (W : I → ℝ) := ∀ᶠ i in U.f, (1:ℝ) ≤ W i

/-- A career primed over every focal sticker (not yet witnessing the
XY receipt grasp). -/
structure ReadyToPlay (R : Rig s o l) (x : Slab o l a U) (f : Face)
    (W : I → ℝ) : Prop where
  age : (R.crew x f W).years.Age U (R.button W)
    (fun _ => S.clock.totalDim) x.d f x.m
  runs : (R.crew x f W).Runs
  retune : (R.crew x f W).st.Retune
  supply {q} : f.White q → ∃ k : Sticker I, k.fare = q ∧ k.Focal (R.crew x f W).st
  solo {k : Sticker I} : k.Focal (R.crew x f W).st →
    ∃ X, Buoy.Valid (R.crew x f W).lot ⟨k,X⟩ ∧ Billable (R.crew x f W) ⟨k,X⟩ 1
  accepts {t c} : Buoy.Valid (R.crew x f W).lot t →
    Billable (R.crew x f W) t c →
    Actual.Films.Primed ((R.crew x f W).footage (R.showFilm x f W) t) U x.T c

structure Festival (R : Rig s o l) (x : Slab o l a U)
    (g : Dial l a) (W : I → ℝ) : Prop where
  running : Running U W
  ready : Ready U (R.button W) (fun _ => S.clock.totalDim) g.pair x.m
  crew {f} : Side g f → ReadyToPlay R x f W

abbrev Well.recordZoom {p : Nat.Primes} {l : S.Scope p} {Y : Script}
    (x : Well l a U Y) := fun i => (x.m.tray i).badgeZoom

/-- Calibration, precision plate and unary posting data. -/
structure Hardware (D : Daylight S) (R : Rig s o l) : Prop where
  ready : G.Ready
  keyed : R.tailor.Key s
  written (m : (B.script S o.sys).Record) : m.Sound →
    Written m.tray (R.actor.chart m).book (R.actor.gear m)
  exposes : R.Exposes
  lights : KH.PointLights D o R.plate R.tag

structure Booth (D : Daylight S) (R : Rig s o l) (x : Slab o l a U) (g : Dial l a) : Prop where
  licensed : x.Licensed D R.ask g
  meter : x.Meter (B.fuel S)
  ignite {k} : x.Orders g k →
    Ignition D g.pair.face (x.book o g k) x.recordZoom x.d.epoch
  festival {W} : Running U W → Festival R x g W

/-- Actual gate at one dial. Opens on every Licensed Era appointment. -/
structure Gate (D : Daylight S) (R : Rig s o l) (g : Dial l a) : Prop where
  hw : Hardware D R
  pavilion : Pavilion D o R.ask g
  opens {I : Type} {U : UFrame I} {x : Slab o l a U} :
    x.Licensed D R.ask g → Booth D R x g

end OAI.NumberTheory.Langlands.LatticeModifications.Oasis

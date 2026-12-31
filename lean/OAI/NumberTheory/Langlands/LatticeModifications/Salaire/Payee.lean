module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill
public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Rider

/-!
# Salary: packet screen
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory
open Emission Supply PIT Cuisine Hold
open scoped Ac Topology

namespace Salaire

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {Y : Face}
variable [Serre.Available.{0}]

/-- Canonical packet scene at a Year wharf. Its readings have the same
value category as the bare scene, with maps to the bare values. -/
structure Payee (x : Years K S) (U : UFrame I) (m : S.Records) (Y : Face) where
  D : Type
  [yaw : AddCommGroup D]
  ι : Type
  head : Heading D ι
  orders : Orders (x.machine m) D
  obj (p : Sheet (x.machine m).N D) : (bowl U (x.lamp m)).C
  map (p q) : MX (x.machine m) p.box q.box → Mor (obj p) (obj q)
  berth (p) : Mor (obj p) (meal U (x.lamp m) p.box)
  mode : Seal.Mode

namespace Payee

attribute [instance] yaw
variable (g : Payee x U m Y)

abbrev M (_ : Payee x U m Y) := x.machine m
abbrev p (_ : Payee x U m Y) := x.lamp m
abbrev v (_ : Payee x U m Y) := x.viewer m
abbrev t (_ : Payee x U m Y) := x.scenery.stamp m Y
abbrev G (_ : Payee x U m Y) := (bowl U (x.lamp m)).C
abbrev hedge (_ : Payee x U m Y) := yard x U m Y

@[instance_reducible] def E : Edict g.M g.D g.ι where
  toWharf := x.wharf m U Y
  head := g.head
  toOrders := g.orders

@[instance_reducible] def B : Playbill g.M g.D g.ι where
  edict := g.E
  grove := g.hedge.grove
  stamp := g.t
  reader := ⟨bowl U g.p, g.obj, g.map⟩

abbrev studio := g.B.studio
abbrev scene := g.B.scene g.head.cone
abbrev C := (g.scene.sec g.mode).C
abbrev gen := g.scene.gen g.mode
abbrev Seed := g.B.seeds.Obj
abbrev Packet := g.E.Packet

abbrev plate (a : g.Seed) (q : g.Packet) := g.B.plate a q.val
abbrev grain (a : g.Seed) := a.1.val
abbrev width (a : g.Seed) (q : g.Packet) := (g.plate a q).tag.width
abbrev fee (a : g.Seed) (q : g.Packet) := (g.plate a q).tag.yaw
abbrev mass (a : g.Seed) (q : g.Packet) :=
  rank g.M U (g.grain a).box * rank g.M U q.val.box
abbrev live (a : g.Seed) (q : g.Packet) := g.head.live (g.width a q) (g.fee a q)
abbrev seat (a : g.Seed) (q : g.Packet) := g.berth (g.plate a q)
abbrev roll := g.B.roll

abbrev testTape (a : g.Seed) {q r : g.Packet} (f : q ⟶ r) :
    Tape g.M (g.plate a q).box (g.plate a r).box :=
  ((g.E.program.rep f).wl _).tape g.v.mask
abbrev seedTape {a b : g.Seed} (f : g.B.seeds.edge a b) (q : g.Packet) :
    Tape g.M (g.plate a q).box (g.plate b q).box :=
  (g.B.stampMX (g.B.grove.mx _ f) q.val).tape g.v.mask

open Flight

/-- Salary geometry. Subsistence at positive interior, and
readings with fees reduced arbitrarily close to no fee. -/
structure Canopy (vol : Qty → ℝ) (rate : Qty → g.D → ℝ) : Prop where
  year : Staffed x U m Y
  head : g.head.Valid Y
  worth : Worthy (m.station U Y) g.p vol
  price {a q} : g.live a q → len g.G (g.roll.obj a q) = g.mass a q * rate (g.width a q) (g.fee a q)
  relief {w w' d} : Sunny Y w → g.head.pos w d → Sunny Y w' → ∀ ε : ℝ, 0 < ε →
    ∃ d', g.head.eff (d - d') ∧ g.head.pos w d' ∧ g.head.pos w' d' ∧
      vol w' ≤ rate w' d' + ε
  mono {a q} : g.live a q → (g.seat a q).Monic
  test {a q r} : g.live a q → g.live a r → ∀ f : q ⟶ r,
    g.roll.map a f ≫ₐ g.seat a r = g.seat a q ≫ₐ mealMap U g.p (g.testTape a f)
  seed {a b q} : g.live a q → g.live b q → ∀ f : g.B.seeds.edge a b,
    g.roll.stroke f q ≫ₐ g.seat b q = g.seat a q ≫ₐ mealMap U g.p (g.seedTape f q)

def bare (x : Years K S) (U : UFrame I) (m : S.Records) (Y : Face)
    (mode : Seal.Mode) : Payee x U m Y where
  D := Idle
  ι := Y
  head := Y.plainHead
  orders := (x.edict m U Y).toOrders
  obj p := meal U (x.lamp m) p.box
  map _ _ f := mealMap U (x.lamp m) (f.tape (x.viewer m).mask)
  berth _ := aid _
  mode := mode

end Payee
end Salaire

end OAI.NumberTheory.Langlands.LatticeModifications

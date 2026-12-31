module

public import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Gear.GearFacts
public import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Payee.Groove
public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.CacheAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Payee.Facts

/-!
Gear post for an acorn corner.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option backward.isDefEq.lazyProjDelta false
open _root_.CategoryTheory
open Emission Supply PIT Cuisine Hold
open scoped Ac Topology

namespace Salaire

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {Y : Face}
variable [Serre.Available.{0}]

open Cache.Freight

namespace Gear
variable (k : Gear x U m Y) (g : Payee x U m Y) (a : g.Seed)

variable {g} (j : g.Acorn)

def post : Post j.rider where
  Z := k.face
  width := k.width g a j.packet
  mass := k.mass g a j.packet
  a := k.joint g a j.packet
  seat := g.grain (k.load g a)
  route := k.route g a j.packet

theorem pays [Hold.API] (s : Staffed x U m Y) (sun : Flight.Sunny Y (j.width a)) :
    (k.post a j).Pays := by
  have h : j.rider.Here (g.grain a) := ⟨a.1.property, sun⟩
  unfold post width mass
  rw [Payee.Acorn.width_eq, Payee.Acorn.mass_eq]
  cases k with
  | unary =>
    exact Hold.API.single (j.ready s) h (g.ranks a.1)
  | pair e d p =>
    rw [pair_width]
    exact Hold.API.double (j.ready s) e d p h (g.ranks a.1)

end Gear
end Salaire

end OAI.NumberTheory.Langlands.LatticeModifications

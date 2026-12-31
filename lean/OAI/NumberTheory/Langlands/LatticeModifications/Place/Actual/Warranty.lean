module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Tape
public import OAI.NumberTheory.Langlands.LatticeModifications.Income
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Podium.Charter

/-!
# Warranty for an Actual tape
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place
open Filter
open scoped _root_.Topology Ac

open Supply
variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop} [QLinear B.N]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {g : Foundry B S}
variable {d : Podium B} {p : Nat.Primes}

variable {l : S.Scope p} {y : ℕ → S.QuakeShape}

namespace Actual
variable (m : Actual B p)


variable [VelocityKit.{0}]

structure Warranty (s : g.Shop) (l : S.Scope p) (H : Fleet B.rates p) : Prop where
  ready : g.Ready
  official : s.Official
  gears : B.gears = H.gears S.chassis
  polished : m.Polished
  rent : m.toPodium.Rent
  aligned : m.toPodium.Aligned g.rank
  member : H.Member m.singer
  income : m.outpost.Income l

namespace Warranty

variable {m} {s : g.Shop} {H : Fleet B.rates p} (h : m.Warranty s l H)

include h
omit [QLinear B.N] in
theorem charter : m.toPodium.Charter s where
  ready := h.ready
  official := h.official
  rent := h.rent
  aligned := h.aligned

omit [QLinear B.N] in
theorem tuned : m.toPodium.Tuned g := Podium.tuned h.aligned h.ready

omit [QLinear B.N] in
theorem fuel : B.fuel S = H.ore S := congrArg (Fuel.mk S.clock.totalDim) h.gears

abbrev plate := m.plate h.polished s l
abbrev tape := m.tape h.polished s h.tuned l

end Warranty

end Actual
end OAI.NumberTheory.Langlands.LatticeModifications.Place

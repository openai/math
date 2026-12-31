module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Notes
public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Shop.Official
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Conductive

/-!
# Charter of a year, securing its Tailor Key
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place
open Filter
open scoped _root_.Topology Ac
variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop} [QLinear B.N]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {g : Foundry B S}
variable {d : Podium B} {p : Nat.Primes}

attribute [local instance] Podium.minusQ

namespace Podium

/-- For issuing years. Independent of era economics. -/
structure Charter (d : Podium B) (s : g.Shop) : Prop where
  ready : g.Ready
  official : s.Official
  rent : d.Rent
  aligned : d.Aligned g.rank

variable {s : g.Shop} (h : d.Charter s)
include h

omit [QLinear B.N] [GenericKit] in
theorem Charter.tuned : d.Tuned g := Podium.tuned h.aligned h.ready

theorem Charter.staffed (t : Issuer d) : (t.costume s).Staffed where
  rank := h.aligned
  seeds := h.rent.seeds
  tests := h.rent.tests
  separate := h.rent.separate
  room := h.rent.room
  supply := h.rent.armor_supply

theorem Charter.key (t : Issuer d) : t.tailor.Key s :=
  h.official.key t.conductive (h.staffed t)

end Podium

end OAI.NumberTheory.Langlands.LatticeModifications.Place

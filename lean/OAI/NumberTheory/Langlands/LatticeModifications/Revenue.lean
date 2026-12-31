module

public import OAI.NumberTheory.Langlands.LatticeModifications.Buyer
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Vacancy

/-!
# Revenue law at a horizontal pulse

At M with ordinary appointment license, slot fit and gate,
clears iff escrow (forward always; reverse under pledged).

Consequently at any eligible station, through either slot, if
our pulses can be pledged at a larger system, we only need
escrow (aggregate width assay at M) to issue payments.

Here law only; intended to be available on Day.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo Wall Moray Plaza

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} {D : Daylight S} {r : Reservoir} {c : Census}
  {I : Type} {U : UFrame I}

namespace Dais

/-- Stationary purchase, single-slot law. -/
structure Revenue (W : Palace S) (D : Daylight S) (r : Reservoir) : Prop where
  escrows {P : Pulp W} {g : Rise P.l Unit} {Q : Pantry g}
      {K : Set S.clock.Color} {f : Face} {j : ℕ} {v : S.FanMap} :
    P.Clears D r Q K f j v →
    P.Escrow D Q K f j v
  clears {P : Pulp W} {g : Rise P.l Unit} {Q : Pantry g}
      {K : Set S.clock.Color} {f : Face} {j : ℕ} {v : S.FanMap} :
    P.Viable → f ⊆ P.face → P.seat.sys.Attained → Q.Gate r K P.t f j →
    P.Pledged D Q K f j v →
    P.Escrow D Q K f j v →
    P.Clears D r Q K f j v

end Dais

namespace Plaza.Station
variable (H : Station W U)

abbrev Pledged (D : Daylight S) (b : Bool) (v : S.FanMap) :=
  H.p.Pledged D H.salon.pantry H.K (H.till b) (H.tillNo b) v

abbrev Escrow (D : Daylight S) (b : Bool) (v : S.FanMap) :=
  H.p.Escrow D H.salon.pantry H.K (H.till b) (H.tillNo b) v

end Plaza.Station

namespace Dais.Revenue

variable (h : Revenue W D r) {H : Plaza.Station W U} {b : Bool} {v : S.FanMap}
include h

theorem buys (site : H.Site D r) (pledged : H.Pledged D b v)
    (escrow : H.Escrow D b v) : ∃ o, H.Clear D r b ⟨v, o⟩ :=
  h.clears site.viable (site.till_sub _) site.attained (site.till_gate _) pledged escrow

theorem iff_escrow (site : H.Site D r) (pledged : H.Pledged D b v) :
    (∃ o, H.Clear D r b ⟨v, o⟩) ↔ H.Escrow D b v :=
  ⟨h.escrows (P := H.p) (Q := H.salon.pantry) (K := H.K) (f := H.till b)
    (j := H.tillNo b) (v := v), h.buys site pledged⟩

end Dais.Revenue

end OAI.NumberTheory.Langlands.LatticeModifications

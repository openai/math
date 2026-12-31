module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Chime
public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Sunrise
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Pigment

/-!
# Prism: positive receipts for the bare-year chime

When a deposit fits bare years, any price realized via the bare price
along a strictly positive rational line has horizontal receipts into
the paid reader at the upstairs years, both for that line and a fan.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Rees Teller Wall Emission

set_option autoImplicit false

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {r : Roster} {S : Wall.Shape r}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records}
  {p : x.Wide} {Q : Counter S F}
  {D : Deposit (m.station U F) (x.wide p m) Q}
  {b : x.Buttons} {j : ℕ → ℕ} {H : F → ℚ}

@[instance_reducible]
def pod (D : Deposit (m.station U F) (x.wide p m) Q) (H : F → ℚ) : Pod S (x.machine m) :=
  ⟨x.wharf m U F, Q, H, D.layer.toOrders⟩

variable [Serre.Available.{0}]

@[instance_reducible]
def seat (x : Years K T) (U : UFrame I) (F : Face) (m : T.Records)
    (w : Kiosk (x.machine m)) : Kiosk (x.machine m) :=
  { w with hedge := (x.stage U).hedge m F
           pred := (x.garden U F m).Grown
           viewer := x.viewer m }

class Prism : Prop where
  ready {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] [Probe.PricingAPI]
    {T : Theme I} {r : Roster} {S : Wall.Shape r}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records}
    {p : x.Wide} {Q : Counter S F}
    {D : Deposit (m.station U F) (x.wide p m) Q}
    {b : x.Buttons} {j : ℕ → ℕ} {H : F → ℚ}
    (h : D.Fits b j) (w : Kiosk (x.machine m))
    (final : w.left.Final (m.station U F))
    (pos : ∀ i, 0 < H i) :
    SunReady (pod D H) (seat x U F m w) (D.office.reader U) (x.chime U F m H)

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny

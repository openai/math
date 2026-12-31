module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Swap
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Station.Retune
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Aura

/-!
# Requirements of the Wheel pricing theorem

Warm-up pricing stage. Supplies `PriceTest`, thus enables
issuing Peak vouchers. Uses the pressure test at ordinary buyers;
thus swap and coupon stability. The one requirement on geometry
is the economics of actual Era prices. No additional relationship
between width paint and the peak orchard is needed at this stage!

`BankKit` supplies the result.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Ministry Supply Custodian Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

/-- Year dial for the room. -/
def dial (Q : Ministry.Floor r h e) : LongBridge.Dial (room r L) where
  W := Q.W
  key i k := (h i).alpha ((h i).width * (k / Q.W))

variable [Serre.Available.{0}]

/-- Inputs on top of stability + economics. -/
structure Wind (Q : Ministry.Floor r h e) : Prop where
  retune : r.Retune
  swap : Swap r L
  tight (P : Plate L) (x y : Qty) : Squeeze r x y P P → Tight r x y P P
  dial_valid : (dial Q).Valid
  pad : 0 ≤ r.pad

/-- Pricing prerequisites. -/
structure Bank (Q : Ministry.Floor r h e) (paint : Worth.Paint S r) : Prop where
  basic : Q.Basic
  cone : Worth.Cone r Q.D e Q.Z
  ceiling : Worth.Ceiling r Q.D e paint Q.Z
  bite : Worth.Bite r Q.D e paint Q.Z
  bound (C : ℝ) :
    ∃ R : ℝ, ∀ᶠ i in r.U.f, ∀ α, Worth.ok r Q.D i α → ‖r.here α.width‖ ≤ C →
      ∃ x ≤ R, (Worth.reg Q.D Q.Z i α).Fiscal x
  wind : Wind Q
  coupon {j : ℝ} : 0 < j → ∀ᶠ n in atTop, ∀ a : Worth.Mask S,
    let P := Q.screen (e.coupon n a j 0)
    ∀ x, Squeeze r x x P P

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Ministry

/-- Wheel pricing theorem (class for closure wiring). -/
class BankKit : Prop where
  price {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
    {e : Eagle s Ω}
    {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}
    [Serre.Available.{0}] {Q : Ministry.Floor r h e}
    {paint : Worth.Paint S r} :
    Bank Q paint → PriceTest r Q.D e paint Q.Z

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk

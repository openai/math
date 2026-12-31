module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Award
public import OAI.NumberTheory.Langlands.LatticeModifications.Deposit

/-!
# Cash register

The deposit for a unary era with compatible pricing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period

open Filter PIT Supply Teller Pillar Bakery Wall
open scoped Ac

variable {I : Type} {M : Machine I} {R : Roster} {S : Wall.Shape R}

/-- Salary geometry and input for a monthly account. -/
structure Till (s : Station I) (v : Viewer M) (h : Holders v.lamp) (Q : Counter S s.F) where
  σ : Type
  O : Orchard σ
  era : Period s h O
  price : O.Prices Q
  sun : ℝ → Sun M

namespace Till

variable {s : Station I} {v : Viewer M} {h : Holders v.lamp} {Q : Counter S s.F}
  (a : Till s v h Q)

def salary : Salary s v Q :=
  ⟨a.σ, a.O, a.era.annual, a.price⟩

def fee : Q.Yaw →+ a.O.Fee := a.salary.fee

def deposit : Deposit s v Q :=
  ⟨a.salary, a.sun, a.era.award a.fee⟩

def reel : Reel M Q.Yaw := a.era.reel a.fee

structure Opened : Prop where
  bank : a.era.Bank
  mild : Mild s
  one : s.F.HasOneSlot
  healthy : Q.Healthy
  tiler : a.price.Tiler
  paint (u) : a.era.paint u = a.price.pigment u
  mix : a.O.native.Mixable
  lamps : ∀ᶠ i in s.U.f, (v.lamp i).Good
  squeeze : a.era.annual.Squeezed
  acts (t : ℝ) : 0 < t → ∀ i X, (a.sun t).acts v i X = (a.era.scalar t i).app _

structure Active : Prop where
  posted : a.deposit.Posted
  reel : a.deposit.Capital a.reel
  reserve : a.era.Reserve a.fee

end Till

class TillKit : Prop where
  active {I : Type} {M : Machine I} {R : Roster} {S : Wall.Shape R}
    {s : Station I} {v : Viewer M} {h : Holders v.lamp} {Q : Counter S s.F}
    {a : Till s v h Q} : a.Opened → a.Active

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period

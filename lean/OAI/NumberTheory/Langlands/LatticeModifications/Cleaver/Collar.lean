module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Perch.Lot
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Quartz
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Check

/-! # Collars: two deposits at a Perch -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver

open PIT Supply Wall Cache Emission Peak Rees Teller _root_.CategoryTheory

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {F G : Face} {m : T.Records} {p : x.Wide}
    {r : Roster} {S : Wall.Shape r}

/-- Two deposits and geometry.
Treated as at two (possibly differently resized)
layouts as soon as the perch is fixed. -/
structure Collar (h : Perch x U F G m) (p : x.Wide) (S : Wall.Shape r) where
  X : Counter S F
  Y : Counter S G
  dx : Deposit (m.station U F) (h.ex.wide p m) X
  dy : Deposit (m.station U G) (h.ey.wide p m) Y
  H : F → ℚ
  J : G → ℚ

namespace Collar

variable {h : Perch x U F G m} (D : Collar h p S)
variable [Serre.Available.{0}]

abbrev left := D.dx.post D.H
abbrev right := D.dy.post D.J
abbrev A := D.dx.berth.mint
structure Receivers where
  fx : D.dx.berth.feasible
  fy : D.dy.berth.feasible
  θx : h.X ⟶ (D.dx.drawer fx).C
  θy : h.Y ⟶ (D.dy.drawer fy).C

variable {D} (e : D.Receivers)
namespace Receivers

def OK := D.dx.Check e.fx e.θx ∧ D.dy.Check e.fy e.θy
end Receivers
variable (D)

/-- One choice of static wheels.
Classification by readies at a layout. -/
structure Gears (b : x.Buttons) (n : ℕ → ℕ) where
  tx : h.ex.Daywheel b n m F
  ty : h.ey.Daywheel b n m G
  qx : D.dx.Quartz tx
  qy : D.dy.Quartz ty

variable {D} {b : x.Buttons} {n : ℕ → ℕ}
namespace Gears
variable (w : D.Gears b n)

abbrev px := w.qx.glass D.H
abbrev py := w.qy.glass D.J

def Ready := w.tx.Ready U F ∧ w.ty.Ready U G

end Gears

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar

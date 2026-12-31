module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Bank
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.FromInk
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Salary

/-!
# Receipt income vs salary
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp

open ArithmeticIntersections Arith Supply Emission Rush _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Wall
open Ordnance.ChartBook

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}

variable {R : Roster} {X : Wall.Shape R} {A : Ordnance X}

variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Filter AG

variable [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [BookLaw] [BareLaw]
  {P : Pulp W} {pol : P.act.Polished} {g : Face} {c : Seal.Mode} {T : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Tariff}

theorem Bank.receive_pays {d : A.ChartBook g} (p : P.Bank pol g c d)
    (h : P.Duty pol)
    (pays : ∀ᶠ w in atTop, (p.localWidth w).Pays T)
    (ne : g.Nonempty)
    {b : U.Branch V} {w : J → ℝ} (far : b.Far w)
    {i : P.SeatPad U} (hi : (P.patch I).Fits ⊤ g P.face i) :
    (p.receive b w i).Pays T :=
  ((h.finale far).shot ne hi).ink_pays (bareLaw ..)
    (far.lim.eventually pays)

theorem Bank.receive_income [BM (Space R.k)] [WTProgram R] {d : Dial X g}
    (p : P.Bank pol g c (A.alcove d))
    (h : P.Duty pol)
    (pays : ∀ᶠ w in atTop, (p.localWidth w).Pays T)
    {x n e} (st : WTProgram.State A d x n e)
    (z) (t : P.Tariff pol c)
    (hz : ∀ᶠ w in atTop, (p.localWidth w).income x n e z = t.fee g P.face P.t w)
    (ne : g.Nonempty)
    {b : U.Branch V} {w : J → ℝ} (far : b.Far w)
    {i : P.SeatPad U} (hi : (P.patch I).Fits ⊤ g P.face i) :
    (p.receive b w i).income x n e z =
      (P.toll g)⁻¹ • P.salary pol t g b w i :=
  ((h.finale far).shot ne hi).ink_income (bareLaw ..)
    (far.lim.eventually pays) st z t (far.lim.eventually hz)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp

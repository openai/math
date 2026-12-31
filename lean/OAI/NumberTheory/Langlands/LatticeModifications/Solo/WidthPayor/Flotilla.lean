module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Payor
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.FromInk
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw

/-!
# The fleet of terminal width raters
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo
open _root_.Filter

open ArithmeticIntersections Arith Supply Emission Rush Wall
set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}

variable [W.Installed] [Payroll W] [Desk W] [BareLaw]
  {D : Daylight S} {r : Reservoir} {c : Census} {P : Pulp W} {g : Rise P.l Unit}
  {z : g.Tags} {G : Face} {j : ℕ} {d : Diadem g} {κ : Crown d}

theorem WidthPayor.fleet (pay : WidthPayor W D r c)
    {I : Type} {U : UFrame I} {i : P.SeatPad U}
    {J : Type} {V : UFrame J} {b : U.Branch V} {w : J → ℝ}
    (E : P.Brief z G j κ c) (far : b.Far w)
    (fit : (P.patch I).Fits ⊤ G P.face i)
    (mode : Seal.Mode) :
    Ordnance.ChartBook.Bounty.Fleet V (fun t => (P.till z G j κ mode).localWidth (w t))
      (tariff S.clock.totalDim) := by
  have s := (E.viable.duty.finale far).shot E.ne fit
  refine ⟨s.ink_crew (bareLaw ..), ?_⟩
  filter_upwards [far.lim.eventually (eventually_ge_atTop 1)] with t h
  rw [Pulp.localWage mode h]
  exact pay.paysWidth E h (E.viable.duty.actDeck_terminal E.sub E.ne h) mode

end OAI.NumberTheory.Langlands.LatticeModifications.Solo

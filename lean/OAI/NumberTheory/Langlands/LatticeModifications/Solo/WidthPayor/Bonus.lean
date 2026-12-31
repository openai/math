module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Payor
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Bank.WispyTransfer
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Bank.Payout

/-! # Promotion of width payment to rank -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Rush XP Moray Filigree Wall AG _root_.Filter
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Couture

namespace WidthPayor

variable {W : Palace S} [W.Installed] [Payroll W]
  {D : Daylight S} {r : Reservoir} {c : Census} (b : WidthPayor W D r c)
variable {P : Pulp W} {g : Rise P.l Unit} {z : g.Tags} {d : Diadem g}
  {k : Crown d} {G : Face} {j : ℕ}

open Pulp

variable [Desk W]

include b

private lemma pays (E : P.Brief z G j k c) (mode : Seal.Mode) :
    ∀ᶠ H in atTop,
      ((P.till z G j k mode).localWidth H).Pays (tariff S.clock.totalDim) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H h
  rw [localWage mode h]
  exact b.paysWidth E h (E.viable.duty.actDeck_terminal E.sub E.ne h) mode

variable [Gusts W]
  [Dust.ChartKit] [W.Equipped] [RankQuotients.{0}] [PyreLaw]
  [BookLaw] [SealLaw] [Price.InitialAPI]
  [Theme.GrowLaw] [CableKit] [BareLaw]

theorem promote : Payor W D r c where
  toWidthPayor := b
  rankGrant E _ _ _ _ _ _ far _ hi _ _ _ _ h _ aligned _ ha mode mode' := by
    have duty := E.viable.duty
    have path := (h.stairs (b.port _) E.viable.toFits _ ha).gallery duty duty.gust
    refine Pulp.Bank.receive_grant _ duty path ?_ E.ne far hi
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with H hH
    rw [localWage mode hH]
    exact b.grant E hH (duty.actDeck_terminal E.sub E.ne hH) h aligned ha mode mode'
  recall E _ _ _ _ _ _ far _ hi mode := by
    rw [← E.toll]
    have h := (E.viable.duty.finale far).shot E.ne hi
    exact (h.ink_fleet (bareLaw ..) (far.lim.eventually (b.pays E mode))).recalls
      (h.ink_src (bareLaw ..)) (h.direct_passport (bareLaw ..))
  pays E _ _ _ _ _ _ far _ hi mode := Pulp.Bank.receive_pays _ E.viable.duty (b.pays E mode) E.ne far hi
  payout E _ _ _ _ _ _ far _ hi _ _ _ _ _ _ st y t align := by
    rw [← E.toll]
    refine Pulp.Bank.receive_income _ E.viable.duty (b.pays E _) st y t ?_ E.ne far hi
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with H hH
    rw [localWage _ hH]
    exact align hH

end WidthPayor
end OAI.NumberTheory.Langlands.LatticeModifications.Solo

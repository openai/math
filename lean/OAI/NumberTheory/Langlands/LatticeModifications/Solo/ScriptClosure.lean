module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Scripted
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.WispyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather
import OAI.NumberTheory.Langlands.LatticeModifications.LaunchClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PairInvariantClosure
import OAI.NumberTheory.Langlands.LatticeModifications.MultiplexDay
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.CloseTill
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.RateClosure

/-!
# Marker reading at Day
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open Wall _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab WT AG AG.Space _root_.Filter
open scoped AG.Concrete LatticeModifications.Concrete
set_option autoImplicit false

theorem scripted [DayKit] [Reamp.{0}] :
    ∀ᶠ t in Day.daytime, Payroll t.W ∧
    BookLaw ∧ SealLaw ∧ TillLaw ∧ Collapse.RateTheorem ∧
    ∀ [Payroll t.W] (P : Pulp t.W),
      let R := P.l.roster Unit
      ∃ _ : MarkProper R.p R.k R.n R.E,
      ∃ _ : MarkActionLaws R.p R.k R.n R.E, ∃ _ : ReelBase R,
        R.Valid ∧ ChowPointAPI R.k ∧ ProperCancel (Space R.k) ∧ Launch R ∧
        ∀ {g : Rise P.l Unit} {z : g.Tags} {G j} {d : Diadem g} {k : Crown d},
          P.Brief z G j k t.c → P.CoversPanel G → P.Scripted z G j k t.c := by
  let := Price.InitialAPI.proved
  let := Lab.BookLaw.proved
  let := sealLaw
  let := tillLaw
  let := Collapse.rateTheorem
  filter_upwards [payday, weather, payor, Day.producer] with t payroll weather pay pro
  refine ⟨payroll, inferInstance, sealLaw, tillLaw, Collapse.rateTheorem, ?_⟩
  intro _ P
  let := weather.1
  obtain ⟨_, m, b, v, c, r, basis⟩ := compact_charge (P.l.roster Unit)
  exact ⟨m, inferInstance, b, v, c, r, basis, fun h a =>
    h.scripted basis pay
      (pro P.p P.strong P.e P.l (Payroll.warranty P.toDonor)) a⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Solo

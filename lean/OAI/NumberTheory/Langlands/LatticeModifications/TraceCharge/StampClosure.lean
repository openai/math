module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Stamping
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.DenomProof
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Brief.Primed
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.WispyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.LaunchClosure

/-! # Day denomination -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo _root_.Filter
open scoped AG.Concrete Concrete

theorem stamping [DayKit] [Reamp.{0}] :
    ∀ᶠ t in Day.daytime, ∀ [Payroll t.W], Stamping t.W t.c := by
  let := Price.InitialAPI.proved
  let := Lab.BookLaw.proved
  let := themeGrow
  let := cableKit
  let := Emission.bareDepotLaw
  filter_upwards [weather, payor] with t both pay payroll
  let := both.1
  constructor
  intro s _ _
  obtain ⟨_,_,_,_,_,_,launch⟩ := compact_charge s.roster
  apply Denom.via_payor s pay
  · intro k e
    have b := s.plateBrief k
    rw [Concrete.chosenProgram_eq]
    exact (launch.sound b.ready).state _ (b.valid s.ready.basis) _ _ e
  · intro k e
    have b := s.plateBrief k
    rw [Concrete.chosenProgram_eq]
    exact (launch.sound b.ready).injectBound _ (b.valid s.ready.basis) _ _ e

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

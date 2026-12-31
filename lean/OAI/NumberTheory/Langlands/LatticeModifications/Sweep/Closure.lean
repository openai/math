module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Dash
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Pinion
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Current
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Fade
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Force
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Dock
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Assay
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Sprint
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Step
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Docks
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Transmit
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.FadeRF
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Propel
import OAI.NumberTheory.Langlands.Price.BrodyProof
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.RFClosure
import OAI.NumberTheory.Langlands.BUP.UltraClosure

/-!
# Sweep closures.

Activation spine; depends on upstream closure files.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

attribute [local instance]
  Price.brody_closed BUP.law_closed Probe.rfAPI

theorem docks_closed : Docks := by
  exact docks

theorem flex_closed : FlexAPI := by
  exact flexAPI

theorem step_closed : StepAPI := by
  exact stepAPI

variable [Probe.PricingAPI]

theorem pinion_closed : PinionAPI := by
  exact pinionAPI

theorem fade_closed : FadeAPI := by
  exact fadeAPI

theorem force_closed : ForceAPI := by
  have := docks_closed
  exact forceAPI

theorem current_closed : CurrentAPI := by
  have := force_closed
  have := fade_closed
  exact currentAPI

theorem dash_closed : DashAPI := by
  have := current_closed
  have := flex_closed
  exact dashAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep

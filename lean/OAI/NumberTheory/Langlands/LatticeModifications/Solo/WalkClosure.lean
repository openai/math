module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.WalkPermit
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.WalkProof
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MorayClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure
import OAI.NumberTheory.Langlands.LatticeModifications.GapWalk.Closure

/-! # Activation: gap walks at an appointment -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open _root_.Filter
open scoped AG.Concrete Concrete

theorem walkPermit [DayKit] [Reamp.{0}] :
    ∀ᶠ t in Day.daytime, WalkPermit t.W t.d t.r := by
  let := GapWalk.law
  let := Dust.chartKit
  let := themeGrow
  let := Emission.bareDepotLaw
  filter_upwards [Day.port, weather] with t b both
  let := both.1
  let := both.2
  exact b.walkPermit

end OAI.NumberTheory.Langlands.LatticeModifications.Solo

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.ReadStep
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.ReadStepProof
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MorayClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure
import OAI.NumberTheory.Langlands.LatticeModifications.GapWalk.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.CoreLaw.CoreClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.MotionLaw.MotionClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Morning.MorningClosure

/-!
# Day placement: record decoding movement
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

open _root_.Filter
open scoped AG.Concrete Concrete

theorem readStep [DayKit] [Reamp.{0}] [DG.Db.Law] :
    ∀ᶠ t in Day.daytime, ReadStep t.W t.r t.d := by
  have := Oriel.whAPI
  have := Oriel.bureauAPI
  have := Dust.chartKit
  have := GapWalk.law
  filter_upwards [Day.port, Solo.weather] with t port h
  have := h.1
  have := h.2
  have := Pair.Illum.CoreLaw.proved
  have := Pair.Illum.MotionLaw.proved
  have := Emission.bareDepotLaw
  have := themeGrow
  have := Solo.Morning.proved t.W
  exact .launch port

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza

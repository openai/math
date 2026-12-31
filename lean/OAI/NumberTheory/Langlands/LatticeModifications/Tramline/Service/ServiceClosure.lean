module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tramline.Service
import OAI.NumberTheory.Langlands.LatticeModifications.Tramline.Install
import OAI.NumberTheory.Langlands.LatticeModifications.Tramline.Tester
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.CoreLaw.CoreClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.RFClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Facets.FacetsClosure

/-! # Service closure -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tramline

public theorem Service.proved : Service := by
  have := haveCanvasLaw
  have := haveCastLaw
  have := DayLaw.proved
  have := Test.rfLaw
  have := Pair.Illum.CoreLaw.proved
  exact {
    facets := Pair.Illum.Facets.proved
    ready x _ _ _ age inert :=
      ⟨install_bare age inert x.finder, haveCanvasLaw, tester_valid x age⟩ }

end OAI.NumberTheory.Langlands.LatticeModifications.Tramline

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.VenueCertificate.Certificate
import OAI.NumberTheory.Langlands.LatticeModifications.CloseEval
import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.CloseYield
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Close
import OAI.NumberTheory.Langlands.LatticeModifications.ZenithLaw.CloseNoon
import OAI.NumberTheory.Langlands.LatticeModifications.Markhouse.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseEden
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.LooseClosure

/-! # Presentation certificate -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port

open Supply FullTest

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]

-- Control cost of defeq on projections
set_option backward.isDefEq.lazyProjDelta false

theorem venueCertificate (P : Port K T) {p s d} (h : P.x.Age P.U p s d P.F P.m) :
    VenueCertificate P s d := by
  have := ZenithLaw.proved
  have := haveCanvasLaw
  have := haveCastLaw
  have := haveEdenLaw
  have := paintLaw
  have := surfaceLaw
  have := paintLawLL
  have t := (ZenithLaw.polished h).toProduction
  have v := t.valid
  obtain ⟨i, j⟩ := Markhouse.legacy P h
  refine
    { earned := h.licence
      full := Extension.full h
      bench := v.bench
      sightline := fun m {_} => v.sightline m
      display := ?_
      production := t
      epoch := i
      last := j
      tester := fun a => ⟨SurfaceLaw.holds P h a, (PaintLawLL.launch P h).2 _ a⟩
      run := fun a => P.run h a
      united := P.united h }
  intro m Y y Q k z hz
  exact (v.watch _ y (v.sightline m y).some).display k hz

end OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port

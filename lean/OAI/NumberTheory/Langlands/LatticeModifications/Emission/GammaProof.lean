module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Gamma
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.Ticket
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.FeedAbacus
import OAI.NumberTheory.Langlands.LatticeModifications.Stairs
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.Production.SeenLine
import OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Single.CrossLine
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Regular.Couple
import OAI.NumberTheory.Langlands.LatticeModifications.WidenPin

/-!
# Gamma width proof
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open PIT Supply _root_.CategoryTheory DG Probe
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I} {S : Theme I}
    {P : PairYears K S} {s : P.Slides} {r : ℝ} {F : Face} {m : S.Records}
    {bt : P.yr.Buttons} {n : ℕ → ℕ}
    [Serre.Available.{0}]

local notation "B" => Theme.Show.bill (P.yr.stage U) F m
local notation "W" => Theme.Show.bill (P.wide.stage U) F m

set_option backward.isDefEq.lazyProjDelta false in
private lemma gamma [CanvasLaw] [SpanLaw] [Shuttle.TicketLaw] [DayLaw] [CastLaw]
    (h : P.Regular U r s) (c : P.Both U bt n F m) :
    P.GammaWidth U F m h := by
  obtain ⟨_,wide⟩ := c.wide
  obtain ⟨_,narrow⟩ := c.yr
  intro p paired ow ob Y Z g l y z φ f a
  obtain ⟨_,_,_,_,k,v,w,e,b,t,rfl⟩ := paired
  let j := Abacus.mk (B).stamp k
  have src := wide.prod.castLine g y v t
  have dst := ((narrow.prod.castLine l z w t).post l.metal f).transfer
    ((j.roll B).matchPost a)
  rw [mul_comm] at dst
  have thread := h.casing j c (wide.prod.toStocked.high v.pencil e)
  have width := SpanLaw.widens ⟨s,h⟩ c .direct
  have pin : Widen.Pinned (P.resize U F m .direct) := width.pinned.choose_spec.pin
  obtain ⟨i,d⟩ := narrow.single.crossLine width g thread b pin src dst
  exact ⟨i, fun _ live => d _ live live⟩

omit [Serre.Available] in
theorem gammaWidthBuild [CanvasLaw] [SpanLaw] [Shuttle.TicketLaw] [DayLaw] [CastLaw] :
    GammaWidthLaw where
  gamma h _ := gamma h

end OAI.NumberTheory.Langlands.LatticeModifications.Emission

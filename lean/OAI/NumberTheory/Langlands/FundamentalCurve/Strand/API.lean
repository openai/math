module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Funded
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Residual
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Visits
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Trials
public import OAI.NumberTheory.Langlands.TowerSpectrum

/-!
# Single axis : main API

Paper 2 fc:axes:ap, fc:axes:profile.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand

open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

namespace Venue

structure Laws (D : Venue L) : Prop extends D.Plays, D.Funded,
  D.Heights, D.Endpoints, D.TrialLaws, D.WireTrialLaws, D.Pairing,
  D.Correspondence, D.Bills where
  orbits : OnOrbit L
  pins : D.Pins
  ideals : D.Ideals (baseMap L)
  visit {V} (c : Cell V) : D.Visit (baseMap L) V (D.spot V) (D.inlet V)
  leftover : ∃ r, D.Residual r

open Tower.Level

variable [B.Valid] [T.Valid] [HaveSpectrum] {M : T.Level}
    (D : Venue L) (E : Venue M)

/-- Lengths and effective profiles pull along changes of level. -/
structure Pulls (h : L ≤ M) (i : BasedMap (L.horiz false).F (M.horiz false).F) : Prop where
  trace (x X s) : E.trace x (i.c X) s = D.trace (restrictPt h x) X s
  takes : Gauge.Takes i.c
  divisor {f g P} : D.Represents f P → Gauge.TakenSeq i.c f g →
    E.Represents g (P ∘ restrictPt h)

  trial {C : Ac} {V : C → Type} {I : Type} {X : C}
      (x d) (F : AF C L.H.B) (t : PPTrial V I X)
      (y : ∀ {Y}, V Y → Sb (L.H.gen (F Y))) (age : I → ℝ) :
    E.trialLen x d (F.seq i.bundleAF) t (fun j => i.g.sub (y j)) age =
      D.trialLen (restrictPt h x) d F t y age

structure Joint (h : L ≤ M) : Prop where
  eta : MeasurePreserving (restrictPt h) (eta M) (eta L)
  cell {V} (c : Cell V) : Cell (restrictPt h ⁻¹' V)
  spot {V} (c : Cell V) : E.spot (restrictPt h ⁻¹' V) = D.spot V
  incl (i : BasedMap (L.horiz false).F (M.horiz false).F) :
    L.D.sub.IsInclusion M.D.sub i → D.Pulls E h i
  wire {V : B.R.N → Type} {I : Type} {X : B.R.N}
      (x d) (t : PPTrial V I X)
      (y : ∀ {Y}, V Y → L.D.sub.sys.pred Y)
      (z : ∀ {Y}, V Y → M.D.sub.sys.pred Y) (age : I → ℝ)
      (agree : ∀ {Y} (j : V Y), L.D.sub.incl (y j) = M.D.sub.incl (z j)) :
    E.wireTrialLen x d t z age = D.wireTrialLen (restrictPt h x) d t y age
  ideal {P} : InCone (Strand.eta L) P →
    E.ideal (baseMap M) (P ∘ restrictPt h) = D.ideal (baseMap L) P

end Venue

class HaveVenues : Prop extends HaveSpectrum where
  venues {B : Base} [B.R.NeutralTensor] [B.Valid] (T : Tower B)
      [T.Valid] [SecondCountableTopology T.K] :
    ∃ D : (L : T.Level) → Venue L,
      (∀ L, (D L).Laws) ∧ (∀ {L M} (h : L ≤ M), (D L).Joint (D M) h)

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand

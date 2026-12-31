module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.WidenBasic

/-!
# Widening the year stations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open PIT Supply Filter _root_.CategoryTheory DG
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
    {S : Theme I} {T : Theme J}
    [Serre.Available.{0}]

abbrev Years.plate (x : Years K S) (U : UFrame I) (c : Seal.Mode) (F : Face) (m : S.Records) :=
  (x.scene U F m).bedplate c

namespace PairYears

variable (P : PairYears K S)

def widen (U : UFrame I) (c : Seal.Mode) (F : Face) (m : S.Records) :
    (P.yr.venue U c F m).C ⟶ (P.wide.venue U c F m).C :=
  (P.yr.plate U c F m).widen (P.wide.plate U c F m)

/-- Stations grown in both widths with common knobs. Deck witnesses may vary. -/
structure Both (U : UFrame I) (p : P.yr.Buttons) (s : ℕ → ℕ) (F : Face)
    (m : S.Records) : Prop where
  yr : ∃ d, P.yr.Age U p s d F m
  wide : ∃ d, P.wide.Age U p s d F m

end PairYears

/-- Fundamental Bare widening law. -/
class SpanLaw : Prop where
  widens [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
      {P : PairYears K S} {U : UFrame I} {r} :
    P.Spans U r → ∀ {p s F m}, P.Both U p s F m → ∀ c,
      (P.yr.plate U c F m).Widening (P.wide.plate U c F m) r (P.widen U c F m)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission

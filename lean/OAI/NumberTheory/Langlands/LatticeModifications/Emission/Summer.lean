module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Actor
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Summer

/-!
# Width and yearly actors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply PIT

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {U : UFrame I}
    {x : Years K S} {P : PairYears K S} {r : ℝ} {b : P.yr.Buttons} {n : ℕ → ℕ}
    {F : Face} {m : S.Records}
    [Serre.Available.{0}] [Years.SummerLaw]

lemma Years.Sweet.whistles (h : x.Sweet U F m) (c : Seal.Mode) :
    (x.plate U c F m).Whistles Bench.Thread.wt h.isOpen.carriage (h.actor c) :=
  ⟨(h.revel c).factor, h.rides c⟩

/-- The sweet yearly actions intertwine along widening (no coherence axiom claimed). -/
lemma PairYears.Spans.dslide_actor [SpanLaw] [DayLaw] [SealLaw]
    (w : P.Spans U r) (k : P.Both U b n F m) (c : Seal.Mode) :
    (k.yr.choose_spec.sweet.actor c).action.DSlide
      (k.wide.choose_spec.sweet.actor c).action (P.widen U c F m) :=
  w.dslide k (k.yr.choose_spec.sweet.whistles c) (k.wide.choose_spec.sweet.whistles c)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission

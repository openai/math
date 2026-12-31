module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Slide

/-!
# Years with a second width
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open PIT Supply Filter _root_.CategoryTheory DG
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
    {S : Theme I} {T : Theme J}

/-- Two widths of the same years, differing only in the Lamp. -/
structure PairYears (K : Ac.{0}) [Tensor K] {I : Type} (S : Theme I) where
  yr : Years K S
  lamp (i : I) : Lamp (yr i).bench

namespace PairYears

variable (P : PairYears K S)

abbrev wide : Years K S :=
  fun i => { P.yr i with lamp := P.lamp i }

abbrev pull (f : J → I) : PairYears K (S.pull f) :=
  ⟨P.yr.pull f, fun j => P.lamp (f j)⟩

abbrev Slides := ∀ i, Bench.Eye.Slide (P.yr i).lamp.eye (P.lamp i).eye

/-- Validity of slide data with positive limiting scale ratio. -/
def Regular (U : UFrame I) (r : ℝ) (s : P.Slides) : Prop :=
  0 < r ∧ ∃ t : I → ℝ, Tendsto t U.f (nhds r) ∧ ∀ᶠ i in U.f, (s i).Valid (t i)

/-- Observation width variation. -/
def Spans (U : UFrame I) (r : ℝ) : Prop :=
  ∃ s, P.Regular U r s

lemma Spans.pos {P : PairYears K S} {r} : P.Spans U r → 0 < r :=
  fun ⟨_, h⟩ => h.1

end PairYears

end OAI.NumberTheory.Langlands.LatticeModifications.Emission

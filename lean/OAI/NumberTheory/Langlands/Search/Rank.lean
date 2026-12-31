module

public import OAI.NumberTheory.Langlands.RankedBasic

/-! Rank conventions in the search engine. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Search

/-- Total rank, used as denominator to normalize. -/
abbrev den (L : Type*) [CompleteLattice L] [Ranked L] : ℝ :=
  rk (⊤ : L)

end OAI.NumberTheory.Langlands.Search

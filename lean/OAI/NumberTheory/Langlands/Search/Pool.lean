module

public import OAI.NumberTheory.Langlands.Search.Window
public import OAI.NumberTheory.Langlands.Score.Score

/-! Spike pool. The engine uses exact input scores, not finite proxies, for its pool. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Search

def pool (g n : ℕ) {L S : Type} [CompleteLattice L] [CompleteLattice S] {α : Type}
    (H : Score L → Score S) (F : α → Win g n → Score L) (z : ℝ) : S :=
  ⨆ i, ⨆ t, (H (F i t)).ge (high g n z)

end OAI.NumberTheory.Langlands.Search

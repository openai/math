module

public import OAI.NumberTheory.Langlands.RankSub
public import OAI.NumberTheory.Langlands.Score.ScoreDegreeDefs
public import OAI.NumberTheory.Langlands.Degree.HNDefs

/-!
# Projection of flags (definitions)

See Paper 5, "Projection of flags under arithmetic extension".
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Score

variable {L : Type*} [CompleteLattice L]

/-- The flag lives on the given subset of cuts. -/
def Over (F : Score L) (s : Set L) : Prop :=
  ∀ t, F.ge t ∈ s

variable [Ranked L]

open scoped Classical in
/-- Projection onto a closed sublattice. -/
def project (F : Score L) (s : Set L) : Score L :=
  if hs : IsRankSub s then (F.degree + Degree.barrier hs).hn else 0

theorem project_eq (F : Score L) {s : Set L} (hs : IsRankSub s) :
    F.project s = (F.degree + Degree.barrier hs).hn := by
  rw [project, dite_eq_left hs]

end OAI.NumberTheory.Langlands.Score

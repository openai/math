module

public import OAI.NumberTheory.Langlands.ScoreLaw
public import OAI.NumberTheory.Langlands.DegreeAlgebra

/-!
# Score as degree (definition)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Score

variable {L : Type*} [CompleteLattice L] [Ranked L]

open scoped Classical in
/-- Degree given by pairing with a fixed score. Meant for L¹ in a `CutOK`
lattice (which guarantees we don't use the fallback). -/
def degree (F : Score L) : Degree L :=
  if h : ∃ D : Degree L, ∀ x, D x = ↑(F.pair (ind x)) then h.choose else 0

theorem degree_apply_of_exists {F : Score L}
    (h : ∃ D : Degree L, ∀ x, D x = ↑(F.pair (ind x))) (x : L) :
    F.degree x = ↑(F.pair (ind x)) := by
  rw [degree, dite_eq_left h]
  exact h.choose_spec x

end OAI.NumberTheory.Langlands.Score

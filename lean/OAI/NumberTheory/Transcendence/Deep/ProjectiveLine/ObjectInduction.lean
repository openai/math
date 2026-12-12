module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Induction

/-! # Resolution induction

Interface for a form of resolution-based induction, reducing arbitrary
separated finite type schemes over fields of characteristic zero to
smooth affines. For example, given a comparison between theories
satisfying MV descent, it suffices to check isomorphy on smooth affines.

Unlike `SchFTInduction`, this result doesn't involve homotopy invariance,
Nisnevich descent, or predicates on *maps*.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

/-- Descent for a single MV square (open or abstract blowup). -/
def MVClosed {S : Scheme} (P : SFT S → Prop) : Prop :=
  ∀ {Z X Y W : SFT S}
    (i : Z ⟶ X) (f : Y ⟶ X) (g : W ⟶ Z) (j : W ⟶ Y),
    IsMVExcision i.hom f.hom → IsPullback g.hom j.hom i.hom f.hom →
    P Z → P Y → P W → P X

/-- Resolution induction. -/
class ResolutionInduction : Prop where
  complete {K : Type} [Field K] [CharZero K]
    (P : SchFT K → Prop) (mv : MVClosed P)
    (smooth : ∀ X : SchFT K, Smooth X.π → IsAffine X.X → P X) :
    ∀ X, P X

end OAI.NumberTheory.Transcendence

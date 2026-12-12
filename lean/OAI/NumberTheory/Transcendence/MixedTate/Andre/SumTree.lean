module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Defs

/-! # Semisimplicity and additive closure -/

@[expose] public section

open Function Matrix

namespace OAI.NumberTheory.Transcendence.Groups.RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*}
  {n : Type} [DecidableEq n] [Fintype n]

/-- The system is semisimple: every quotient map has a section. -/
def EpiSplit (X : RSys K I n) : Prop :=
  ∀ ⦃m : Type⦄ [DecidableEq m] [Fintype m] ⦃Y : RSys K I m⦄ ⦃f⦄,
    X.IsHom Y f → Surjective f.mulVec → ∃ g, Y.IsHom X g ∧ f * g = 1

namespace Pred

/-- A nonempty finite sum of atoms in the given predicate. -/
inductive SumTree (p : Pred K I) : Pred K I where
  | of ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄ :
      p A → SumTree p A
  | sum ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ :
      SumTree p A → SumTree p B → SumTree p (A.sum B)

end Pred
end OAI.NumberTheory.Transcendence.Groups.RSys

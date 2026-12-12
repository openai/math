module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Defs

/-!
# Tensor presentation

Here a tensor word is a product of letters and duals, and a tensor sum
is a finite sum of tensor words. We include empty words (unit), so
the empty sum is redundant when we also take subquotients.

See `Normal.lean` for equivalence with closure under tensor operations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys.Pred

variable {K : IntermediateField ℚ ℂ} {I : Type*}

/-- Product of letters and dual letters. -/
inductive TensorWord (p : Pred K I) : Pred K I where
  | letter {n} [DecidableEq n] [Fintype n] {X : RSys K I n} :
      p X → p.TensorWord X
  | dualLetter {n} [DecidableEq n] [Fintype n] {X : RSys K I n} :
      p X → p.TensorWord X.dual
  | unit : p.TensorWord (unit K I)
  | tens {n m} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      {X : RSys K I n} {Y : RSys K I m} :
      p.TensorWord X → p.TensorWord Y → p.TensorWord (X.tens Y)

/-- Sum of products of letters and dual letters. -/
inductive TensorSum (p : Pred K I) : Pred K I where
  | word {n} [DecidableEq n] [Fintype n] {X : RSys K I n} :
      p.TensorWord X → p.TensorSum X
  | sum {n m} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      {X : RSys K I n} {Y : RSys K I m} :
      p.TensorSum X → p.TensorSum Y → p.TensorSum (X.sum Y)

/-- Tensor presentation: subquotient of a tensor sum. -/
def Presented (p : Pred K I) : Pred K I :=
  fun _ _ _ X => ∃ (m : FI) (Y : RSys K I m), p.TensorSum Y ∧ X.Subquotient Y

lemma tensorWord_le (p : Pred K I) : p.TensorWord ≤ p.Generate := by
  intro n _ _ X h
  induction h with
  | letter h => exact .of h
  | dualLetter h => exact .dual (.of h)
  | unit => exact .unit
  | tens _ _ hx hy => exact .tens hx hy

lemma tensorSum_le (p : Pred K I) : p.TensorSum ≤ p.Generate := by
  intro n _ _ X h
  induction h with
  | word h => exact p.tensorWord_le _ _ _ _ h
  | sum _ _ hx hy => exact .sum hx hy

lemma presented_le (p : Pred K I) : p.Presented ≤ p.Generate := by
  rintro n _ _ X ⟨m, Y, h, hXY⟩
  exact .subquotient (p.tensorSum_le _ _ _ _ h) hXY

end OAI.NumberTheory.Transcendence.Groups.RSys.Pred

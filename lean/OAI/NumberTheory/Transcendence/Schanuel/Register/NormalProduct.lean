module
public import OAI.NumberTheory.Transcendence.Schanuel.Register.ProductLaws
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Recurrence
import OAI.NumberTheory.Transcendence.Schanuel.Growth.NormalRegister

/-!
# Normality of products
-/

public section
namespace OAI.NumberTheory.Transcendence.Schanuel.Register

open Growth LimitState
open scoped Alphabet

variable {ι : Type} [StateSpace.Facts] {B : ScaledFamily ι} {n : ι → ℕ}

theorem normal_lineup {α : Type} [Finite α] {x y : α → Register B n Unit} :
    Normal (lineup x) (lineup y) ↔ ∀ i, Normal (x i) (y i) := by
  refine Finite.induction_empty_option
    (P := fun α => ∀ [Finite α] (x y : α → Register B n Unit),
      Normal (lineup x) (lineup y) ↔ ∀ i, Normal (x i) (y i)) ?_ ?_ ?_ α x y
  · intro α β e ih _ x y
    have := Finite.of_equiv β e.symm
    rw [← normal_reindex e.symm, reindex_lineup, reindex_lineup, ih]
    exact e.forall_congr (fun _ => Iff.rfl)
  · intro _ x y; rw [Subsingleton.elim x y]; simp
  · intro α _ ih _ x y
    rw [← normal_reindex (Equiv.optionEquivSumPUnit.{0} α),
      reindex_lineup, reindex_lineup, lineup_sum, lineup_sum, normal_pair, ih,
      lineup_unit, lineup_unit, Option.forall]
    exact and_comm

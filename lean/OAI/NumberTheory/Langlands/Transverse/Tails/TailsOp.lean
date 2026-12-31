module

public import OAI.NumberTheory.Langlands.Transverse.Tails
public import OAI.NumberTheory.Langlands.TensorOp

/-!
# Tails in the opposite
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac


variable {C : Ac.{0}} [Tensor C] {r : C → ℝ}

theorem Tails.op (h : Tails r) : Tails (fun X : C.op => r X.unop) := by
  intro A hA
  obtain ⟨B,hB,iso⟩ := h (fun n => (A n).unop) hA
  refine ⟨fun n => (B n).op,hB,fun n => ?_⟩
  obtain ⟨e⟩ := iso n
  exact ⟨e.symm.op⟩

end OAI.NumberTheory.Langlands.Transverse

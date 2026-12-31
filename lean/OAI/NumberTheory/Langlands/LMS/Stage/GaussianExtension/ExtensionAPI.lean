module

public import OAI.NumberTheory.Langlands.LMS.Stage.Output
public import OAI.NumberTheory.Langlands.LMS.Stage.Jump.RackJump
public import OAI.NumberTheory.Langlands.Swap

/-!
# Gaussian extension (Paper 7, Wave) — interface

Use via `[GaussianExtension]`; for closure/integration only see `ExtensionClosure`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LMS.Stage

/-- Existence of Gaussian extensions. See `Output` and `Jump.Preserves`. -/
class GaussianExtension : Prop where
  extend {V : Type} {n : V → ℝ} {C : Ac.{0}} [Tensor C] [Rows C] (S : Stage C n) :
    ∃ (D : Ac.{0}) (_ : Tensor D) (_ : Rows D) (T : Stage D n),
      T.Stable ∧ ∃ j : S.Jump T,
        j.Preserves ∧ ∀ (K : LabelKit) (a : S.Anchor K), Nonempty (Output j a)

end OAI.NumberTheory.Langlands.LMS.Stage

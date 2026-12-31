module

public import OAI.NumberTheory.Langlands.LMS.Stage.Jump.GliftJump
public import OAI.NumberTheory.Langlands.Preserves

/-!
# Propagation through Gaussian jumps: predicate
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LMS.Stage

variable {C D : Ac.{0}} [Tensor C] [Rows C] [Tensor D] [Rows D]
  {V : Type} {n : V → ℝ} {S : Stage C n} {T : Stage D n}

/-- The jump transports joint Jensen tests at the local sites. -/
abbrev Jump.Preserves (j : Jump S T) : Prop :=
  ∀ v, Rack.Preserves (S.L v) (T.L v) j.reg.row (j.map (.loc v))

end OAI.NumberTheory.Langlands.LMS.Stage

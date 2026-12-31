module

public import OAI.NumberTheory.Langlands.Transverse.FlagAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralEchoAPI.NeutralAPI
public import OAI.NumberTheory.Langlands.Transverse.Echo.StairConclusion
import OAI.NumberTheory.Langlands.Transverse.Strong.FlagProof
import OAI.NumberTheory.Langlands.Transverse.Echo.EchoOp
import OAI.NumberTheory.Langlands.TransverseWeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
public import OAI.NumberTheory.Langlands.OpLength
public import OAI.NumberTheory.Langlands.AbelOp

/-!
# Flag kit via echo
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {r : C → ℝ} {P : PP C}

open ArithmeticIntersections Arith

theorem Echo.flagKit [Abel C] [Measured C] [TensorMeasured C] [LengthComplete C]
    [ApproxAPI] [QLinear C] (E : Echo (len C))
    (sizes : ∀ t : ℝ, 0 ≤ t → ∃ X, len C X = t) : FlagKit (len C) := by
  have t := E.tails (weighting_len C)
  have h := E.strong (weighting_len C) sizes
  exact ⟨t, h, h.flagged t⟩

theorem flagAPI [ApproxAPI] [NeutralEchoAPI]
    [∀ C : Ac.{0}, ∀ [Tensor C] [Abel C] [Measured C] [TensorMeasured C], TensorMeasured C.op] :
    FlagAPI where
  both A _ _ _ sizes := by
    let E := (NeutralEchoAPI.echo A).some
    refine ⟨E.flagKit sizes, ?_⟩
    have op : Echo (len A.N.op) := E.op
    apply op.flagKit
    intro t h
    obtain ⟨X,hX⟩ := sizes t h
    exact ⟨X.op, hX⟩

end OAI.NumberTheory.Langlands.Transverse

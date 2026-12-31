module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver.Field
public import Mathlib.Algebra.Polynomial.Eval.Algebra

/-!
# One-parameter approximation property

For finitely many approximations over a classical field we replan the
parameter. We do *not* assume the field to be approximated by Puiseux
powers of a fixed parameter.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver

open Polynomial

variable {G : Ground} (F : FieldOver G)

def Classical : Prop :=
  ∀ (s : Finset (unitBall F.K)) (r : ℝ), 0 < r →
    ∃ t : unitBall F.K, t ≠ 0 ∧ ‖t‖ < 1 ∧
      ∀ x ∈ s, ∃ f : G.k[X], ‖x - aeval t f‖ < r

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver

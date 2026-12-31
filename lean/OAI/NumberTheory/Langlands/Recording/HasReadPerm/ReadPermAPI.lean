module

public import OAI.NumberTheory.Langlands.Recording.Permutations
public import OAI.NumberTheory.Langlands.Separation.Primitive

/-!
# Separator input for readings in P4
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace Recording

universe u
open Filter Separation

class HasReadPerm : Prop where
  get : ∀ p : ClassPred.{u}, UniformWeak p →
    ∃ H : ℝ, 1 ≤ H ∧
      ∀ᶠ b in atTop, ∀ (C : Ac.{u}) [Abel C] [Measured C] [LengthComplete C] [QLinear C],
        p C → ReadPerm C (Places b) (Sectors b) b H

end OAI.NumberTheory.Langlands.Recording

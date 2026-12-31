module

public import OAI.NumberTheory.Langlands.AutoFamily
public import OAI.NumberTheory.Langlands.HilbRepCore
public import OAI.NumberTheory.Langlands.MGL.AdelicBasic

/-!
# Local factors

Definition only. Later factorization theorems will assert existence and uniqueness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbDual

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

/-- Local factors: each class chosen so its representative embeds on
restriction to the local group, if such a class exists. -/
def loc (π : HilbDual (MGL n (Adele F))) : AutoFamily F n :=
  fun v => π.pullFactor (MGL.single v)

end OAI.NumberTheory.Langlands.HilbDual

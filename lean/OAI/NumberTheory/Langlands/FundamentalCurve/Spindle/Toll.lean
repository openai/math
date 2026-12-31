module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Tree
public import Mathlib.Data.Matrix.Basic

/-!
# Word labels and tolls
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

abbrev BaseToll (Λ : Type) := Λ → Matrix (Fin 2) (Fin 2) ℤ

variable {Λ : Type}

open Classical in
def wordToll (τ : BaseToll Λ) (w : Tree) (ℓ : w.pos → Λ) :
    Matrix (w.pos × Fin 2) (w.pos × Fin 2) ℤ :=
  Matrix.of fun i j =>
    if i.1 = j.1 then τ (ℓ i.1) i.2 j.2 else 0

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Buffer
public import OAI.NumberTheory.Langlands.FundamentalCurve.SheetCol

/-!
Buffer condition on a sheet, for the mixed compatibility argument.
Split from `Mixed` to keep dependencies down.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Var
open scoped Ac

open Spindle
namespace Sheet
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C} {X Y : C}

variable [Measured C]

def Buffered (s : Sheet S X) (Ξ : M.Sq s.w.pos) (E : Degree (Sb X)) (q : ℝ) : Prop :=
  Buffer E fun c y k =>
    (s.col c).reg y ∧ k * M.eval (s.g ⊤) Ξ + q ≤ M.eval ((s.col c).g y) Ξ


module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SheetCol

/-!
# Standard carrier data

`Sleeve` is a carrier with a grading. `Negative` is a sequence of
sleeves, with an external tag (per grade).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Var Mirror

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable (S : Stage M N C)

/-- Finitely filtered carrier. -/
structure Sleeve (X : C) where
  s : Sheet S X
  n : ℕ
  F : FlagChain (Sb X) n

/-- Sequence with externally tagged grades. -/
structure Negative {I : Type} (x : I → C) (Λ : Type) where
  tray (i : I) : Sleeve S (x i)
  tag (i : I) : Fin (tray i).n → Λ

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

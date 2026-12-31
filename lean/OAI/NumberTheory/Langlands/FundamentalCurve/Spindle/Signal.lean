module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Sleeve
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Studio
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Home
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Grade

/-!
# Slot signals
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open CategoryTheory.Langlands

open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}


variable {X Y : C} (l : Sleeve S X)

/-- Grading matching sleeve endpoints. -/
structure Fits (g : Grading X Y (Fin l.n)) : Prop where
  ker (i) : (g.cut i).ker = l.F.lo i
  dom (i) : (g.cut i).dom = l.F.hi i

/-- Signal sent from the word channels into the room slots via a repeated band. -/
def signal (band : l.Band) (w : Tree) (x : M.Probe w.channel) :
    M.Probe (l.s.word w).slot :=
  fun j =>
    let i := keys l.s w j
    ∑ k, band i.2 k • x (i.1,k)

abbrev screen (w : Tree) (c : Col) := (l.s.word w).col c

variable [TensorExact C]

abbrev reel {ι : Type} [Fintype ι] [LinearOrder ι] (g : Grading X Y ι)
    (w : Tree) (c : Col) := c.grade (w.grade g)

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

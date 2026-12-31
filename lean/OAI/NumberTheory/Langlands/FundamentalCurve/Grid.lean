module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.Read
public import OAI.Combinatorics.Langlands.LatExpr

/-! # A grid: horizontal, vertical and marker inputs. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

inductive Grid (α β : Type) where
  | row : α → Grid α β
  | col : β → Grid α β
  | mark : ℝ → Grid α β

namespace WinRead

open Combinatorics.Langlands

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {X : C}
    {α β : Type} (p : WinRead S)

def cell (m : ℝ) (h : α → S.pred X) (v : β → S.pred X) :
    Grid α β → p.pred X
  | .row x => p.sp (h x)
  | .col x => p.sp (v x)
  | .mark t => p.mark (m*t) X

/-- Normalized colength of a lattice expression on a grid. -/
def voids (m : ℝ) (t : LatExpr (Grid α β)) (h : α → S.pred X) (v : β → S.pred X) : ℝ :=
  gap ⊤ (t.eval (p.cell m h v)) / m

end WinRead
end OAI.NumberTheory.Langlands.FundamentalCurve

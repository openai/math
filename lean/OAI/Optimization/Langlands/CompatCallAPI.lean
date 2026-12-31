module

public import OAI.Optimization.Langlands.CellProfit
public import OAI.NumberTheory.Langlands.Degree.CompatDefs

/-!
Effect of an auxiliary finiteness restriction on interval profits.
-/

public section

universe u

namespace OAI.Optimization.Langlands

open NumberTheory.Langlands

/-- Compatibility ensures interval calls are unchanged after restriction
to the domain of a compatible degree. -/
class CompatCallAPI : Prop where
  cell {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
    (D E : Degree L) (hd : D.hn.L2) (he : E.hn.L2)
    {c : ℝ} (hc : D.Compat E c)
    (hsub : ∀ x, E x ≠ ⊥ → D x ≠ ⊥)
    {a b : L} (h : a ≤ b) (ha : E a ≠ ⊥) (hb : E b ≠ ⊥) :
    cellProfit (fun x => E x ≠ ⊥) (fun x => (D x).toReal) h =
    cellProfit (fun x => D x ≠ ⊥) (fun x => (D x).toReal) h

end OAI.Optimization.Langlands

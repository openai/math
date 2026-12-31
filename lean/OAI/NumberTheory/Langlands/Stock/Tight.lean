module

public import OAI.NumberTheory.Langlands.Stock.Basic
public import OAI.NumberTheory.Langlands.StorageLiberate
public import Mathlib.Data.Fintype.Basic

/-!
# Tight stock

Stock prepared with respect to selected wires: batteries can always be
chosen from the smaller category, which also witnesses rank availability.
-/

public section

namespace OAI.NumberTheory.Langlands.Stock

open scoped Ac

variable {N K : Ac} [Tensor N] [Tensor K] {S : Store} (W : Stock N S)

structure Tight (T : TFun K N) : Prop where
  faithful : W.F.Faithful
  has_rank (r : ℝ) (hr : 0 ≤ r) : ∃ X : K, W.rank (T X) = r
  handles (t : S.Region) (ht : S.Tiny t) :
    ∃ E : K, W.rank (T E) = 1 ∧ ∃ f : W.arr (T E) (T E), W.stored.IsHandle t f
  spread {ι : Type} [Fintype ι] {X Y : ι → N} (f : ∀ i, W.arr (X i) (Y i)) {b : S.Region} :
    S.Bank b → (∀ i, W.stored.Supports b (f i)) →
    ∃ (E : K) (u : IsoA (W.F (tUnit N)) (W.F (T E))), W.rank (T E) = 1 ∧
      W.stored.Supports b u.hom ∧ ∀ i, ∃ g, W.F.map g = W.A.openR u (f i)

end OAI.NumberTheory.Langlands.Stock

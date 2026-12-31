module

public import OAI.NumberTheory.Langlands.Row.Limit.RowLimit
public import OAI.NumberTheory.Langlands.QLinear.QLinear

/-!
# Full limits of row systems (API)
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Row

universe u

class LimitTheory : Prop where
  exists_full {ι : Type u} (u : Ultrafilter ι)
    (C : ι → Ac.{u}) [∀ i, Tensor (C i)] [∀ i, Rows (C i)] :
    ∃ (D : Ac.{u}) (_ : Tensor D) (_ : Rows D) (R : Limit u C D),
      R.Full ∧ ((∀ i, QLinear (C i)) → QLinear D)

end OAI.NumberTheory.Langlands.Row

module

public import OAI.NumberTheory.Langlands.TensorCoherence
import OAI.NumberTheory.Langlands.CohNat

/-!
# Reordering tensor shapes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C]


namespace Shape

variable (s t : Shape) (e : s.pos ≃ t.pos)

def reorderCtx : Ctx.Iso ⟨s, e⟩ ⟨t, id⟩ :=
  ⟨e, fun _ => rfl⟩

/-- Reorder positions. -/
def reorder (X : t.pos → C) :
    IsoA (s.eval (fun i => X (e i))) (t.eval X) :=
  (reorderCtx s t e).coh X

theorem reorder_nat {X Y : t.pos → C} (f : ∀ i, Mor (X i) (Y i)) :
    s.map (fun i => f (e i)) ≫ₐ (s.reorder t e Y).hom =
      (s.reorder t e X).hom ≫ₐ t.map f :=
  (reorderCtx s t e).coh_nat f

end Shape
end OAI.NumberTheory.Langlands

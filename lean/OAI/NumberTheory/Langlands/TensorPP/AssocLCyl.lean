module

public import OAI.NumberTheory.Langlands.TensorPP.TensorPP
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.TensorPP.Spectate

/-! Associativity on left cylinders. -/

public section

namespace OAI.NumberTheory.Langlands.TensorPP

open scoped Ac

theorem assoc_lcyl {C : Ac} [Tensor C] {P : PP C} (T : TensorPP P.toRawPP)
    (A X : C) {Y : C} (q : P.pred Y) :
    P.map (tAssoc A X Y).hom (T.lcyl (A ⊗ₒ X) q) = T.lcyl A (T.lcyl X q) := by
  rw [lcyl, ← T.cyl_assoc q A X, ← P.map_seq, ← P.map_seq, tHexagon,
    P.map_seq, ← T.cyl_map, P.map_seq]
  change P.map (A ◁ₐ (tBraid Y X).hom) (T.cyl12 X (T.lcyl A q)) = _
  rw [← T.lcyl_cyl_eq, ← T.lcyl_map]
  rfl

end OAI.NumberTheory.Langlands.TensorPP

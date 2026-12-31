module

public import OAI.NumberTheory.Langlands.WireSys.RankHom
public import OAI.NumberTheory.Langlands.TensorPP.Triple

/-! Ranks for triple cylinders. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys
open scoped Ac

variable {C : Ac} [Tensor C] (S : WireSys C)

/-- Cut on the first two wires. -/
def rankCyl12 (Z : C) {X Y : C} :
    RankHom (S.pred (X ⊗ₒ Y)) (S.pred (X ⊗ₒ Y ⊗ₒ Z)) :=
  (S.rankIso (tAssoc ..)).comp (S.rankCyl Z)

/-- Cut on the outer wires. -/
def rankCyl13 (Y : C) {X Z : C} :
    RankHom (S.pred (X ⊗ₒ Z)) (S.pred (X ⊗ₒ Y ⊗ₒ Z)) :=
  (S.rankIso ((IsoA.refl X).tensor (tBraid ..))).comp (S.rankCyl12 Y)

variable {X Y Z : C}

@[simp] theorem rankCyl12_apply (p : S.pred (X ⊗ₒ Y)) :
    S.rankCyl12 Z p = S.ten.cyl12 Z p := rfl

@[simp] theorem rankCyl13_apply (p : S.pred (X ⊗ₒ Z)) :
    S.rankCyl13 Y p = S.ten.cyl13 Y p := rfl

@[simp] theorem rankCyl12_scale :
    (S.rankCyl12 Z (X := X) (Y := Y)).scale = S.mass Z := by simp [rankCyl12]

@[simp] theorem rankCyl13_scale :
    (S.rankCyl13 Y (X := X) (Z := Z)).scale = S.mass Y := by simp [rankCyl13]

end OAI.NumberTheory.Langlands.WireSys

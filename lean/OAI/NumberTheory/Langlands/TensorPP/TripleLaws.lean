module

public import OAI.NumberTheory.Langlands.TensorPP.Spectate
public import OAI.NumberTheory.Langlands.TensorPP.AssocLCyl
public import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# Cylinder identities on triple products
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.TensorPP

open scoped Ac

variable {C : Ac} [Tensor C] {P : PP C} (T : TensorPP P.toRawPP)
variable {X Y Z : C}

/-- The condition on the second wire. -/
theorem cyl12_lcyl (X Z : C) (b : P.pred Y) :
    T.cyl12 Z (T.lcyl X b) = T.lcyl X (T.cyl Z b) :=
  (T.lcyl_cyl_eq ..).symm

theorem cyl12_cyl (Y Z : C) (a : P.pred X) :
    T.cyl12 Z (T.cyl Y a) = T.cyl (Y ⊗ₒ Z) a :=
  T.cyl_assoc ..

theorem assoc_rect (a : P.pred X) (b : P.pred Y) (c : P.pred Z) :
    P.map (tAssoc X Y Z).hom (T.rect (T.rect a b) c) = T.rect a (T.rect b c) := by
  unfold rect
  rw [cyl_inf, P.map_hom_inf, P.map_hom_inf, T.cyl_assoc, T.assoc_lcyl]
  rw [← cyl12, T.cyl12_lcyl, lcyl_inf, inf_assoc]


theorem cyl13_cyl (Y Z : C) (a : P.pred X) :
    T.cyl13 Y (T.cyl Z a) = T.cyl (Y ⊗ₒ Z) a := by
  rw [cyl13, T.cyl12_cyl, T.cyl_iso]

theorem cyl13_lcyl (X Y : C) (c : P.pred Z) :
    T.cyl13 Y (T.lcyl X c) = T.lcyl X (T.lcyl Y c) := by
  rw [cyl13, T.cyl12_lcyl, ← T.lcyl_map]
  rfl

theorem cyl12_inf (Z : C) (a b : P.pred (X ⊗ₒ Y)) :
    T.cyl12 Z (a ⊓ b) = T.cyl12 Z a ⊓ T.cyl12 Z b :=
  (T.spectate X).cyl_inf (X := Y) Z a b

theorem cyl12_bot (Z : C) :
    T.cyl12 Z (⊥ : P.pred (X ⊗ₒ Y)) = ⊥ :=
  (T.spectate X).cyl_bot (X := Y) Z

theorem cyl12_mono (Z : C) : Monotone (T.cyl12 (X := X) (Y := Y) Z) :=
  fun _ _ h => P.map_mono _ (T.cyl_mono _ h)

theorem cyl12_rect (a : P.pred X) (b : P.pred Y) (Z : C) :
    T.cyl12 Z (T.rect a b) = T.rect a (T.cyl Z b) := by
  unfold rect
  rw [cyl12_inf, cyl12_cyl, cyl12_lcyl]

end OAI.NumberTheory.Langlands.TensorPP

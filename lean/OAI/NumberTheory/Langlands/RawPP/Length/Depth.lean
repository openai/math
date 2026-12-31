module

public import OAI.NumberTheory.Langlands.RawPP.Length.LengthVal
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# A depth inequality from two layers of a window

If the observation of scale a+b is filtered by the observation of scale a on
the quotient and scale b on the subobject, apply this inequality with x,y,z
the specializations of predicates X,Y,Z and w,v those of X+Y,Y+Z.
-/

public section

namespace OAI.NumberTheory.Langlands.RawPP.Length

variable {C : Ac} {S : PP C} {X : C}
variable {G : Type} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]

theorem depth (L : S.Length G) (h : L.Mono)
    {x y z w v : S.pred X} (hxy : x ⊔ y ≤ w) (hyz : y ⊔ z ≤ v)
    (m : S.pred X) :
    L.gap x v ≤ L.gap (x ⊔ m) (y ⊔ m) + L.gap (w ⊓ m) (z ⊓ m) := by
  obtain ⟨hxw, hyw⟩ := sup_le_iff.mp hxy
  obtain ⟨hyv, hzv⟩ := sup_le_iff.mp hyz
  let b := x ⊓ (y ⊔ m)
  have hb : b ≤ w ⊓ m ⊔ y := by
    rw [sup_comm, inf_comm w, ← sup_inf_assoc_of_le m hyw]
    exact le_inf inf_le_right (inf_le_left.trans hxw)
  have g (x y : S.pred X) : L.gap x y = L (x ⊔ y) - L y :=
    sub_eq_sub_iff_add_eq_add.mpr (L.sup_add_inf x y).symm
  have g₁ : L.gap (x ⊔ m) (y ⊔ m) = L.gap x (y ⊔ m) := by
    rw [g, g, sup_assoc, sup_eq_right.mpr (show m ≤ y ⊔ m from le_sup_right)]
  have g₂ : L.gap b v ≤ L.gap (w ⊓ m) v := by
    rw [g, g]
    exact sub_le_sub (h (sup_le (hb.trans (sup_le_sup_left hyv _)) le_sup_right)) le_rfl
  calc
    _ ≤ L x - L (b ⊓ v) :=
      sub_le_sub le_rfl (h (inf_le_inf_right _ (show b ≤ x from inf_le_left)))
    _ = L.gap x (y ⊔ m) + L.gap b v := (sub_add_sub_cancel _ (L b) _).symm
    _ ≤ _ := add_le_add g₁.ge (g₂.trans
      (sub_le_sub le_rfl (h (inf_le_inf_left _ (inf_le_left.trans hzv)))))

end OAI.NumberTheory.Langlands.RawPP.Length

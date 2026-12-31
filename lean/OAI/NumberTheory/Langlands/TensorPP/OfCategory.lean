module

public import OAI.NumberTheory.Langlands.ActionA.ModFun.CylinderPP
public import OAI.CategoryTheory.Langlands.BiexactTensor

/-!
# Tensor PP system of a category
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.TensorPP

open CategoryTheory.Langlands

open scoped Ac

universe u

/-- Replace cylinder operation to improve definitional behaviour. -/
def copy {C : Ac} [Tensor C] {P : RawPP C} (T : TensorPP P)
    (cyl : ∀ Y, ∀ {X}, P.pred X → P.pred (X ⊗ₒ Y)) (h : @cyl = @T.cyl) : TensorPP P where
  cyl := @cyl
  cyl_top := by rw [h]; exact T.cyl_top
  cyl_bot := by rw [h]; exact T.cyl_bot
  cyl_sup := by rw [h]; exact T.cyl_sup
  cyl_inf := by rw [h]; exact T.cyl_inf
  cyl_map := by rw [h]; exact T.cyl_map
  cyl_pre := by rw [h]; exact T.cyl_pre
  cyl_nat := by rw [h]; exact T.cyl_nat
  cyl_assoc := by rw [h]; exact T.cyl_assoc
  cyl_unit := by rw [h]; exact T.cyl_unit

variable (C : Ac.{u}) [Tensor C] [Abel C] [TensorExact C]

/-- Subobject-cylinder action. -/
noncomputable def ofCategory : TensorPP (PP.ofCategory C).toRawPP :=
  let T : TensorPP (PP.ofCategory C).toRawPP :=
    (ActionA.ModFun.id (.regular C)).tensorPP tRight_exact
  T.copy (fun Y {_} => (tRight Y).sub) (by
    funext Y X p
    exact (Mor.aid_push ((tRight Y).sub p)).symm)

theorem ofCategory_cyl (Y : C) {X : C} (p : Sb X) :
    (ofCategory C).cyl Y p = (tRight Y).sub p := rfl

end OAI.NumberTheory.Langlands.TensorPP

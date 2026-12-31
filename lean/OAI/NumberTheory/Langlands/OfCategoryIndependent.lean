module

public import OAI.NumberTheory.Langlands.TFun
public import OAI.NumberTheory.Langlands.TensorPP.OfCategoryInterchange

/-! Tensor-measured categories give independent wire systems. -/

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

universe u

variable (D : Ac.{u}) [Tensor D] [Abel D] [Measured D] [TensorMeasured D]

instance : (WireSys.ofCategory D).Independent where
  rect {X Y} p q := by
    change Sb X at p
    change Sb Y at q
    change (len D).sb ((TensorPP.ofCategory D).rect p q) = len D p.obj * len D q.obj
    rw [TensorPP.ofCategory_rect]
    change (len D).rk (p.incl ⊗ₐ q.incl) = _
    rw [(len D).rk_monic (p.incl_monic.tensor q.incl_monic), len_tObj]

namespace TFun

variable {D} {C : Ac.{u}} [Tensor C] (F : TFun C D) {X Y : C}

theorem wireSys_cyl (p : Sb (F X)) (Y : C) :
    F.wireSys.ten.cyl Y p =
      (F.mul X Y).hom.push ((tRight (F Y)).sub p) := rfl

theorem wireSys_lcyl (X : C) (q : Sb (F Y)) :
    F.wireSys.ten.lcyl X q =
      (F.mul X Y).hom.push ((tLeft (F X)).sub q) := by
  rw [← TensorPP.ofCategory_lcyl]
  exact (TensorPP.ofCategory D).pull_lcyl F X q

theorem wireSys_rect (p : Sb (F X)) (q : Sb (F Y)) :
    F.wireSys.ten.rect p q = (F.mul X Y).hom.push (p.tensor q) := by
  rw [← TensorPP.ofCategory_rect]
  exact (TensorPP.ofCategory D).pull_rect F p q

end TFun

end OAI.NumberTheory.Langlands

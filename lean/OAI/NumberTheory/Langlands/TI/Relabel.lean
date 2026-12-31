module

public import OAI.NumberTheory.Langlands.TFunAcross
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Wire equivalence of naturally isomorphic realizations -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.TI

universe u

variable {C D : Ac.{u}} [Tensor C] [Abel D] [Tensor D] [Measured D] [TensorMeasured D]
  {F G : TFun C D} (i : TI F G) {A B : C}

theorem ppHom_rect (p : F.wireSys.pred A) (q : F.wireSys.pred B) :
    i.ppHom (F.wireSys.ten.rect p q) =
      G.wireSys.ten.rect (i.ppHom p) (i.ppHom q) := by
  rw [F.wireSys_rect, G.wireSys_rect]
  change (i.app _).hom.push _ = _
  rw [← Mor.seq_push, i.mul, Mor.seq_push, Sb.push_tensor]
  rfl

/-- Relabel along the TI. -/
def relabel : F.wireSys.Emb G.wireSys where
  toHom := i.ppHom
  app_cyl B A p := by
    rw [← TensorPP.rect_top, i.ppHom_rect, i.ppHom.app_top, TensorPP.rect_top]
  rk_app {A} p := Length.sb_push_monic _ (i.app A).hom_monic p

theorem relabel_app (p : F.wireSys.pred A) :
    i.relabel p = (i.app A).hom.push p := rfl

@[simp] theorem relabel_symm_app (q : G.wireSys.pred A) :
    i.relabel (i.symm.relabel q) = q := by
  change (i.app A).hom.push ((i.app A).inv.push q) = q
  rw [← Mor.seq_push, IsoA.inv_hom, Mor.aid_push]

@[simp] theorem symm_relabel_app (p : F.wireSys.pred A) :
    i.symm.relabel (i.relabel p) = p :=
  i.symm.relabel_symm_app p

end OAI.NumberTheory.Langlands.TI

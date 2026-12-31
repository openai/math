module

public import OAI.NumberTheory.Langlands.Amplifier
public import OAI.NumberTheory.Langlands.WireSys.OpBasic

/-!
# Amplification on opposite systems
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {S : Store} {B : ChartBook S} {N : Ac} [Tensor N] (K : PackOn B N)

namespace PackOn

omit [Tensor N] in
theorem back {X Y : N} (e f : IsoA X Y) (h : e.hom = f.hom) :
    e.inv.op = f.inv.op :=
  congrArg (fun i => i.inv.op) (IsoA.ext h)

def op : PackOn B N.op where
  bat i := (K.bat i).op
  ren h := (K.ren h).symm.op
  join h := (K.join h).symm.op
  unit := K.unit.symm.op
  ren_one i := back (K.ren _) (.refl _) (K.ren_one i)
  ren_seq h h' := back ((K.ren h).trans (K.ren h')) (K.ren _) (K.ren_seq h h')
  ren_agree hm hn h := by rw [K.ren_agree hm hn h]
  join_ren h hi hj hk :=
    back ((K.join h).trans (K.ren hk)) (((K.ren hi).tensor (K.ren hj)).trans (K.join _))
      (K.join_ren h hi hj hk)
  join_assoc h hl h' hr :=
    back (((tRight _).iso (K.join h)).trans (K.join hl))
      ((tAssoc ..).trans (((tLeft _).iso (K.join h')).trans (K.join hr)))
      (K.join_assoc h hl h' hr)
  join_unit_left i := back (((tRight _).iso K.unit).trans (K.join _)) _ (K.join_unit_left i)
  join_unit_right i := back (((tLeft _).iso K.unit).trans (K.join _)) _ (K.join_unit_right i)
  join_braid h := back ((tBraid ..).trans (K.join h.symm)) _ (K.join_braid h)

variable {i j k : B.Chart} (P : WireSys N) {X : N}

theorem install_op (h : B.Split i j k) (p : P.pred (K.bat j ⊗ₒ X)) :
    P.toOp _ (K.install P h p) = K.op.install P.op h (X := X.op) (P.toOp (K.bat j ⊗ₒ X) p) := by
  rw [install, P.map_hom, P.toOp_pre, P.toOp_lcyl]
  rfl

theorem relocate_op {m} (h : B.Sends m i j) (p : P.pred (K.bat i ⊗ₒ X)) :
    P.toOp _ (K.relocate P h p) = K.op.relocate P.op h (X := X.op) (P.toOp (K.bat i ⊗ₒ X) p) := by
  change P.toOp _ (P.map ((tRight X).iso (K.ren h)).hom p) = _
  rw [P.map_hom, P.toOp_pre]
  rfl

end PackOn

namespace WireSys

variable (P : WireSys N)

/-- Identity on cuts; inverse just switches spectator and opposite. -/
def opSpectate (E : N) (h : P.mass E = 1) :
    (P.op.spectate E.op ((P.mass_op E).trans h)).Emb (P.spectate E h).op where
  toHom := (Emb.id (P.spectate E h).op).toHom
  app_cyl Y X _ := (P.map_hom (tAssoc E X.unop Y.unop) _).symm
  rk_app _ := rfl

namespace Amplifier

variable {K P} {Q : WireSys N} (A : P.Amplifier K Q)

def op : P.op.Amplifier K.op Q.op where
  small i := (P.mass_op (K.bat i)).trans (A.small i)
  base := A.base.op
  hide i := (A.hide i).op.comp (P.opSpectate (K.bat i) (A.small i))
  hide_install {i j k} h {X} p := by
    obtain ⟨p,rfl⟩ := (P.toOp (K.bat j ⊗ₒ X.unop)).surjective p
    erw [← K.install_op P h p]
    exact congrArg (Q.toOp _) (A.hide_install h p)
  hide_lcyl i X p := by
    obtain ⟨p,rfl⟩ := (P.toOp X.unop).surjective p
    erw [← P.toOp_lcyl (K.bat i) p]
    exact congrArg (Q.toOp _) (A.hide_lcyl i p)

theorem op_close (i) {X} (p : P.pred (K.bat i ⊗ₒ X)) :
    A.op.close i (X := X.op) (P.toOp (K.bat i ⊗ₒ X) p) = Q.toOp _ (A.close i p) := rfl

theorem op_full (h : A.Full) : A.op.Full := by
  intro X q
  obtain ⟨q,rfl⟩ := (Q.toOp X.unop).surjective q
  obtain ⟨i,p,rfl⟩ := h q
  exact ⟨i,P.toOp (K.bat i ⊗ₒ X.unop) p,rfl⟩

end Amplifier
end WireSys
end OAI.NumberTheory.Langlands

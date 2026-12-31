module

public import OAI.NumberTheory.Langlands.RawPP.Hom.PPFactor
public import OAI.NumberTheory.Langlands.WireOp
public import OAI.NumberTheory.Langlands.WireSys.Pull
public import OAI.NumberTheory.Langlands.Spec
import OAI.NumberTheory.Langlands.WireSys.Estimates

import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.Ring

/-!
# Operations with the opposite wire system
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac
universe u

variable {C : Ac.{u}} [Tensor C] (S : WireSys C) {X Y : C}

@[simp] theorem gap_toOp (p q : S.pred X) :
    gap (S.toOp _ p) (S.toOp _ q) = gap q p := by
  rw [gap_eq, ← S.toOp_inf, rk_toOp, rk_toOp, inf_comm p q]
  exact sub_sub_sub_cancel_left ..

@[simp] theorem dist_toOp (p q : S.pred X) :
    dist (S.toOp _ p) (S.toOp _ q) = dist p q := by
  change gap _ _ + gap _ _ = gap _ _ + gap _ _
  rw [gap_toOp, gap_toOp, add_comm]

instance [S.Complete] : S.op.Complete where
  completeSpace X :=
    let e := IsometryEquiv.mk (S.toOp X.unop) (Isometry.of_dist_eq S.dist_toOp)
    e.completeSpace_iff.mp inferInstance

theorem toOp_lcyl (X : C) (q : S.pred Y) :
    S.toOp _ (S.ten.lcyl X q) = S.op.ten.lcyl X.op (S.toOp _ q) :=
  congrArg (S.toOp _) (S.map_hom (tBraid Y X) _)

theorem toOp_cores (p : S.pred X) (q : S.pred Y) :
    S.toOp _ (S.ten.cyl Y p ⊔ S.ten.lcyl X q) =
      S.op.ten.rect (S.toOp _ p) (S.toOp _ q) := by
  rw [toOp_sup, toOp_cyl, toOp_lcyl]
  rfl

/-- The independence discrepancy is unchanged by taking opposites. -/
theorem rk_rect_toOp_sub (p : S.pred X) (q : S.pred Y) :
    rk (S.op.ten.rect (S.toOp _ p) (S.toOp _ q)) - rk (S.toOp _ p) * rk (S.toOp _ q) =
      rk (S.ten.rect p q) - rk p * rk q := by
  rw [← toOp_cores]
  change rk (S.toOp _ (S.ten.cyl Y p ⊔ S.ten.lcyl X q)) - _ = _
  rw [rk_toOp, mass_tensor, rk_toOp, rk_toOp,
    eq_sub_of_add_eq (rk_sup_add_rk_inf (S.ten.cyl Y p) (S.ten.lcyl X q)), rk_cyl, rk_lcyl]
  unfold TensorPP.rect
  ring

instance [S.Independent] : S.op.Independent where
  rect {X Y} p q :=
    sub_eq_zero.mp ((S.rk_rect_toOp_sub ((S.toOp X.unop).symm p)
      ((S.toOp Y.unop).symm q)).trans (sub_eq_zero.mpr (S.rk_rect _ _)))

variable {S} {T : WireSys C}

/-- Dual specialization. -/
def Spec.op (s : S.Spec T) : S.op.Spec T.op where
  sp := s.sp
  sp_bot := s.sp_top
  sp_top := s.sp_bot
  inc f _ _ h := (T.gc f.unop _ _).mp (s.inc _ ((S.gc f.unop _ _).mpr h))
  sp_cyl Y := s.sp_cyl Y.unop
  rk_sp {X} p := by
    have e : T.mass X.unop = S.mass X.unop :=
      (congrArg rk s.sp_top.symm).trans (s.rk_sp _)
    exact congrArg₂ (· - ·) e (s.rk_sp p)

theorem Spec.op_sp (s : S.Spec T) (p : S.pred X) :
    s.op.sp (S.toOp _ p) = T.toOp _ (s.sp p) := rfl

def Emb.op (e : S.Emb T) : S.op.Emb T.op where
  app := e.app
  app_top := e.app_bot
  app_bot := e.app_top
  app_sup := e.app_inf
  app_inf := e.app_sup
  app_map f := e.app_pre f.unop
  app_pre f := e.app_map f.unop
  app_cyl Y := e.app_cyl Y.unop
  rk_app := e.spec.op.rk_sp

theorem Emb.op_apply (e : S.Emb T) (p : S.pred X) :
    e.op (S.toOp _ p) = T.toOp _ (e p) := rfl

theorem Emb.surjective_op {e : S.Emb T} (h : e.Surjective) : e.op.Surjective := h

variable (S)

/-- The twice-opposed system is the original, in useful embedding form. -/
def opOp : S.Emb S.op.op where
  toHom := (Emb.id S).toHom
  app_cyl _ _ _ := rfl
  rk_app p :=
    (S.op.rk_toOp (S.toOp _ p)).trans (by rw [mass_op, rk_toOp, sub_sub_cancel])

set_option backward.isDefEq.respectTransparency.types false in
theorem opOp_apply (p : S.pred X) :
    S.opOp p = S.op.toOp _ (S.toOp _ p) := rfl

theorem surjective_opOp : S.opOp.Surjective := fun _ _ => ⟨_, rfl⟩

variable {D : Ac.{u}} [Tensor D]

/-- Pulling along a tensor functor and then opposing agrees with the reverse order. -/
def pullOp (F : TFun D C) : (S.pull F).op.Emb (S.op.pull F.op) where
  toHom := (Emb.id (S.pull F).op).toHom
  app_cyl Y X _ := S.map_hom (F.mul X.unop Y.unop) _
  rk_app _ := rfl

theorem surjective_pullOp (F : TFun D C) : (S.pullOp F).Surjective := fun _ _ => ⟨_, rfl⟩

theorem pullOp_apply (F : TFun D C) {Z : D} (p : S.pred (F Z)) :
    S.pullOp F ((S.pull F).toOp Z p) = S.toOp _ p := rfl

end OAI.NumberTheory.Langlands.WireSys

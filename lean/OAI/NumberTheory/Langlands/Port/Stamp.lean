module

public import OAI.NumberTheory.Langlands.Port.PortSys
public import OAI.NumberTheory.Langlands.Port.TensorEnd
import OAI.NumberTheory.Langlands.Ctx.Emb.PositionPair
import OAI.NumberTheory.Langlands.Port.Laws
import OAI.NumberTheory.Langlands.Ctx.Coherence
import OAI.NumberTheory.Langlands.Port.TensorLaws
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Stamping a placement by swap
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Port

open ArithmeticIntersections Arith

open scoped Ac

open Ctx in
private theorem front {C : Ac} [Tensor C] (X Y Z : C) :
    (refl X).tensor (inl Y Z) = (inl (X ⊗ₒ Y) Z).trans (.ofIso (tAssoc X Y Z)) := by
  let x := leaf X
  let y := leaf Y
  let z := leaf Z
  have h : (Emb.refl x).pair (Emb.inl y z) =
      (Emb.inl (x.pair y) z).trans (Iso.assoc x y z).emb := by
    apply Emb.ext; rintro (_ | _) <;> rfl
  simpa only [Emb.port_pair, Emb.port_inl, Emb.port_refl, Emb.port_trans,
    Iso.port_emb, Iso.coh_assoc] using! congrArg (Emb.port · id) h

variable {R : Arith} [LMS.CompletionTheory.{0}] {A B C D : Row R.B}
    {v : R.Place}

/-- Swap at `id⊗p`, with the initial A coordinate. -/
def sw (p : Port A.obj B.obj) : (A * B).Iso (A * B) :=
  ⟨((refl A.obj).tensor p).insertIso (tBraid ..), rfl⟩

/-- A test for installing `x` in `y` at the port `p`, giving `z`. -/
def Stamp (p : Port A.obj B.obj) (x : v.system A) (y z : v.system B) : Prop :=
  v.system.act (sw p) (v.system.mul x y) = v.system.mul 0 z

omit [LMS.CompletionTheory] in
private theorem sw_trans (p : Port A.obj B.obj) (q : Port B.obj C.obj) :
    sw (A := A) (B := C) (p.trans q) =
      ⟨((refl A.obj).tensor q).insertIso
        (sw (A := A) (B := B) p).toIsoA, rfl⟩ := by
  simp only [sw, ← insertIso_trans, tensor_trans_tensor, refl_trans]

omit [LMS.CompletionTheory] in
private theorem sw_ofIso (p : Port A.obj B.obj) (e : B.Iso C) :
    sw (A := A) (B := C) (p.trans (.ofIso e.toIsoA)) =
      let j := (Row.Iso.refl A).mul e
      j.symm.trans ((sw p).trans j) := by
  rw [sw_trans, ← ofIso_refl, ← ofIso_tensor, insertIso_ofIso]
  rfl

omit [LMS.CompletionTheory] in
private theorem sw_inl (p : Port A.obj B.obj) (C : Row R.B) :
    sw (A := A) (B := B * C) (p.trans (.inl B.obj C.obj)) =
      let j := Row.Iso.mulAssoc A B C
      j.symm.trans (((sw p).mul (.refl C)).trans j) := by
  rw [sw_trans, front, insertIso_trans, insertIso_inl, insertIso_ofIso]
  rfl

namespace Stamp

theorem unique {p : Port A.obj B.obj} {x : v.system A} {y z z' : v.system B}
    (h : Stamp p x y z) (k : Stamp p x y z') : z = z' :=
  (v.system.mul_inj_right _).mp (h.symm.trans k)

variable (p : Port A.obj B.obj) (x : v.system A) (y z : v.system B)

theorem identity : Stamp (refl A.obj) x 0 x := by
  simp only [Stamp, sw, refl_tensor, insertIso_refl]
  exact v.system.act_mulComm ..

theorem iso (e : B.Iso C) :
    Stamp (p.trans (.ofIso e.toIsoA)) x (v.system.act e y) (v.system.act e z) ↔
      Stamp p x y z := by
  have aux (x : v.system A) (y : v.system B) :
      v.system.mul x (v.system.act e y) =
        v.system.act ((Row.Iso.refl A).mul e) (v.system.mul x y) := by
    rw [LMS.act_mul, LMS.act_refl]
  simp only [Stamp, sw_ofIso, LMS.act_trans, aux, LMS.act_symm_act, LMS.act_inj]

theorem extend (w : v.system C) :
    Stamp (p.trans (.inl B.obj C.obj)) x (v.system.mul y w) (v.system.mul z w) ↔
      Stamp p x y z := by
  simp only [Stamp, sw_inl, LMS.act_trans, ← LMS.act_mulAssoc, LMS.act_symm_act, LMS.act_inj,
    LMS.act_mul, LMS.act_refl, LMS.mul_inj_left]

theorem frame (w : v.system C) (e : (B * C).Iso D) :
    Stamp (p.trans (.mk C.obj e.toIsoA)) x
      (v.system.act e (v.system.mul y w))
      (v.system.act e (v.system.mul z w)) ↔ Stamp p x y z := by
  rw [← inl_ofIso, ← trans_assoc]
  exact (iso (p.trans _) x _ _ e).trans (extend ..)

theorem port (q : Port B.obj C.obj) :
    Stamp (p.trans q) x (q.sys (B := C) v y) (q.sys v z) ↔ Stamp p x y z := by
  obtain ⟨_,e,rfl⟩ := q.exists_row
  rw [sys_mk, sys_mk, frame]

theorem zero : Stamp p x 0 (p.sys (B := B) v x) := by
  rw [← sys_zero (A := A) (B := B) p v]
  have h := (port (refl A.obj) x 0 x p).mpr (identity x)
  simpa only [refl_trans] using h

theorem install (w : v.system C) :
    Stamp (inl A.obj C.obj) x (v.system.mul 0 w) (v.system.mul x w) := by
  have h := (extend (refl A.obj) x 0 x w).mpr (identity x)
  simpa only [refl_trans] using h

theorem installed (w : v.system C) (q : Port (A * C).obj D.obj) :
    Stamp ((inl A.obj C.obj).trans q) x
      (((inr A.obj C.obj).trans q).sys (B := D) v w) (q.sys v (v.system.mul x w)) := by
  rw [sys_trans (B := A * C), sys_inr]
  exact (port ..).mpr (install ..)

end Stamp

end OAI.NumberTheory.Langlands.Port

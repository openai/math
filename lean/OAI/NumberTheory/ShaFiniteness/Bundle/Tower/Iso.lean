module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Hom

/-! Isomorphisms of towers. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj
namespace Tower

variable {H : Stage} {M : H.Motion} {T S : Tower M}

structure Iso (T S : Tower M) extends hom : T ⟶ₜ S where
  inv : S ⟶ₜ T
  left (x) : inv (hom x) = x
  right (x) : hom (inv x) = x

infixr:25 " ≅ₜ " => OAI.NumberTheory.ShaFiniteness.Tower.Iso

namespace Iso

@[ext] theorem ext {e f : T ≅ₜ S} (h : e.hom = f.hom) : e = f := by
  have k : e.inv = f.inv := Hom.ext fun x => by
    calc
      _ = e.inv (f.hom (f.inv x)) := by rw [f.right]
      _ = _ := by rw [← h, e.left]
  cases e; cases f; cases h; cases k; rfl

instance : FunLike (T ≅ₜ S) T S :=
  ⟨fun e => e.hom, fun _ _ h => ext (DFunLike.coe_injective h)⟩

instance : AddMonoidHomClass (T ≅ₜ S) T S where
  map_zero e := map_zero e.hom
  map_add e := map_add e.hom

def symm (e : T ≅ₜ S) : S ≅ₜ T := ⟨e.inv, e.hom, e.right, e.left⟩

@[simp] theorem symm_apply_apply (e : T ≅ₜ S) (x) : e.symm (e x) = x := e.left _
@[simp] theorem apply_symm_apply (e : T ≅ₜ S) (x) : e (e.symm x) = x := e.right _


def refl (T : Tower M) : T ≅ₜ T := ⟨T.id,T.id,fun _ => rfl,fun _ => rfl⟩

def trans {R : Tower M} (e : T ≅ₜ S) (f : S ≅ₜ R) : T ≅ₜ R :=
  ⟨f.hom.comp e.hom, e.inv.comp f.inv,
    fun _ => by rw [Hom.comp_apply,Hom.comp_apply,f.left,e.left],
    fun _ => by rw [Hom.comp_apply,Hom.comp_apply,e.right,f.right]⟩

def toEquiv (e : T ≅ₜ S) : T ≃+ S where
  toFun := e
  invFun := e.symm
  left_inv := e.symm_apply_apply
  right_inv := e.apply_symm_apply
  map_add' := map_add e

end Iso

def rollHom {u hu} (T : Tower (H.trivialMotion u hu)) (s : ℝ) : T ⟶ₜ T where
  toAdd := (T.roll s).toAddMonoidHom
  rolls t x := by
    change T.roll s _ = T.roll t (T.roll s x)
    rw [roll_roll,roll_roll,add_comm]
  safe := by
    intro a
    filter_upwards [eventually_le_atBot (a+s)] with c hc d
    filter_upwards [eventually_ge_atTop (d-s)] with b hb
    let h : T.bar a b ⟶ₒ T.bar (a+s) (b+s) := ⟨T.slide s a b,T.semi_slide s a b⟩
    refine ⟨(T.trim hc (sub_le_iff_le_add.mp hb)).comp h,
      fun x => ⟨T.anti hc (T.roll_mem s x.property),?_⟩⟩
    change T.trim hc _ (T.slide s a b _) = _
    rw [slide_see,trim_see]
    rfl

end OAI.NumberTheory.ShaFiniteness.Tower

module

public import OAI.NumberTheory.Langlands.EN.EntropyPull
public import OAI.NumberTheory.Langlands.EN.CapDefs
public import OAI.NumberTheory.Langlands.KitFun.FunctorAdd
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Pullback preserves Control
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Lab EN

variable {K L : LabelKit} {A B C D : Lab K}

namespace KitFun

variable (F : KitFun K L)

/-- Repeat a family of gates. -/
def fiberGate (e : FiberGate A B C) : FiberGate (F A) (F B) (F C) :=
  .ofGate ((F.mul A B).trans ((F.gate e.gate).trans (F.mul A C).symm))
    (fun _ => F.read_ext fun _ => by simp)

@[simp]
lemma read_fiberGate (i : F.Coord) (e : FiberGate A B C) (x : F A) (y : F B) :
    F.read i ((F.fiberGate e).fiber x y) = e.fiber (F.read i x) (F.read i y) := by
  simp [fiberGate]

lemma mul_fiberGate (e : FiberGate A B C) :
    (F.mul A B).trans (F.gate e.gate) =
      (F.fiberGate e).gate.trans (F.mul A C) :=
  Gate.ext fun _ => F.read_ext fun _ => by simp

lemma fiberGate_pull (e : FiberGate A B C) (f : Map D A) :
    F.fiberGate (e.pull f) = (F.fiberGate e).pull (F.map f) :=
  FiberGate.ext fun _ _ => F.read_ext fun _ => by simp

lemma mul_shear (D : ALab K) (f : Map A D.lab) :
    (F.mul A D.lab).trans (F.gate (shear D f)) =
      (shear (F.addLab D) (F.map f)).trans (F.mul A D.lab) :=
  Gate.ext fun x => F.read_ext fun i => by
    change _ = F.read i (F.mul A D.lab (x.1, F.plus D (x.2, F.map f x.1)))
    simp

end KitFun

namespace EN

variable {G : Geo L} {F : KitFun K L}

lemma displacement_fiberGate_repeated (e : FiberGate A B B)
    (x : State (G.pull F) A) (y : State (G.pull F) B) :
    displacement e.gate (x ⊗ₑ y) =
      displacement (F.fiberGate e).gate (repeated x ⊗ₑ repeated y) := by
  unfold displacement
  rw [← dist_repeated, repeated_push, repeated_tens, ← push_trans, F.mul_fiberGate,
    push_trans, dist_push]

lemma disp_eq_repeated (D : ALab K) (f : Map A D.lab)
    (x : State (G.pull F) A) (y : State (G.pull F) D.lab) :
    disp D f x y = disp (F.addLab D) (F.map f) (repeated x) (repeated y) := by
  unfold disp displacement
  rw [← dist_repeated, repeated_push, repeated_tens, ← push_trans, F.mul_shear,
    push_trans, dist_push]

instance [Control G] : Control (G.pull F) where
  bound D _ f x t e := by
    rw [displacement_fiberGate_repeated, F.fiberGate_pull, disp_eq_repeated,
      repeated_anchor, repeated_anchor]
    exact Control.bound (F.addLab D) (F.map f) (repeated x) t (F.fiberGate e)

end EN
end OAI.NumberTheory.Langlands

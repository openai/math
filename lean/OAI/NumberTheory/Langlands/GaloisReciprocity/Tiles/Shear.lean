module

public import OAI.NumberTheory.Langlands.SurfacePort
public import Mathlib.Algebra.Group.Basic

/-!
# Port operations with x,y,k=y-x
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Shear

variable (A : Alphabet)

abbrev x := Port.left A A
abbrev y := Port.right A A

variable [AddCommGroup A]

/-- k keeping y. -/
def k : Port A (A.prod A) where
  get w := w.2 - w.1
  put w t := (w.2 - t, w.2)
  get_put _ _ := sub_sub_cancel ..
  put_get _ := by simp
  put_put _ _ _ := rfl

/-- y keeping k. -/
def n : Port A (A.prod A) where
  get w := w.2
  put w t := (t - (w.2 - w.1),t)
  get_put _ _ := rfl
  put_get _ := by simp
  put_put _ _ _ := by simp

/-- x keeping k. -/
def z : Port A (A.prod A) where
  get w := w.1
  put w t := (t,w.2 - w.1 + t)
  get_put _ _ := rfl
  put_get _ := by simp
  put_put _ _ _ := by simp

/-- k keeping x. -/
def j : Port A (A.prod A) where
  get w := w.2 - w.1
  put w t := (w.1,t+w.1)
  get_put _ _ := add_sub_cancel_right ..
  put_get _ := by simp
  put_put _ _ _ := rfl

lemma kn : (k A).Apart (n A) := by
  intro w t s; simp [k,n]

lemma jz : (j A).Apart (z A) := by
  intro w t s; simp [j,z]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Shear

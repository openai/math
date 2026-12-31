module

public import OAI.NumberTheory.Langlands.Hyper.H
public import OAI.NumberTheory.Langlands.Hyper.Unit

/-!
# Covariance in the target and classes from sections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {L : Sys k C}
  {U V W : Coeff k C} {m n : ℤ}

namespace H

lemma post_post (f : Cycle V W m) (g : Cycle U V n) (x : H J L U) :
    post f (post g x) = post (f.comp g) x := by
  induction x using H.induction with
  | roof =>
    rw [post_roof, post_roof, post_roof]
    exact roof_congr (by omega) (fun _ _ => rfl)
  | add _ _ hx hy => simp only [map_add, hx, hy]

lemma post_id (x : H J L V) : post (Cycle.id V) x = x := by
  induction x using H.induction with
  | roof =>
    rw [post_roof]
    exact roof_congr (zero_add _) (fun _ _ => rfl)
  | add _ _ hx hy => rw [map_add, hx, hy]

lemma post_congr {f : Cycle V W m} {g : Cycle V W n} (e : m = n)
    (h : ∀ X x, f.app X x = g.app X x) : post (J := J) (L := L) f = post g := by
  subst n; rw [Cycle.ext h]

lemma post_add (f g : Cycle V W m) : post (J := J) (L := L) (f + g) = post f + post g := by
  ext x; rw [LinearMap.add_apply]
  induction x using H.induction with
  | roof =>
    rw [post_roof, post_roof, post_roof, ← map_add]
    rfl
  | add _ _ hx hy => simp only [map_add, hx, hy]; exact add_add_add_comm ..


lemma post_smul (f : Cycle V W m) (r : k) :
    post (J := J) (L := L) (r • f) = r • post f := by
  ext x; rw [LinearMap.smul_apply]
  induction x using H.induction with
  | roof =>
    rw [post_roof, post_roof, ← map_smul]
    rfl
  | add _ _ hx hy => simp only [map_add, hx, hy, smul_add]

/-- A class represented by a global cycle. -/
def cls (J : GrothendieckTopology C) :
    Cycle (L.single 0) V m →ₗ[k] H J L V :=
  roof (.trivial J L)

lemma cls_eq (R : Res J L) (f : Cycle (L.single 0) V m) :
    cls J f = roof R (f.pre R.ε) := (roof_refine R.terminal f).symm

lemma homog_cls (f : Cycle (L.single 0) V m) : (gr J L V).Homog m (cls J f) :=
  homog_roof (.trivial J L) f

lemma post_cls (f : Cycle V W m) (g : Cycle (L.single 0) V n) :
    post f (cls J g) = cls J (f.comp g) := post_roof f (.trivial J L) g

end H

abbrev AbsH (J : GrothendieckTopology C) (V : Coeff k C) := H J (scalars k C) V

end OAI.NumberTheory.Langlands.Hyper

module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Transport
public import OAI.NumberTheory.ShaFiniteness.Flags.Push

/-!
# Transport of flags by endomorphisms

For convenience we give a total operation, defaulting to the identity
when the map isn't bijective.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR Stage Obj Function

variable {C : Stage} [C.Full] {V : C.Obj} (f : V ⟶ₒ V)

open Classical in
def warpIso : RIso V.Cut V.Cut :=
  if h : Bijective f then f.rIso h else 1

variable [FlagTheory.{1}]

def warp : F V.Cut → F V.Cut := push (warpIso f)

lemma cut_warpIso (x : F V.Cut) (t : ℝ) :
    cut (warp f x) t = warpIso f (cut x t) :=
  (warpIso f).toPush.cut_push x t

lemma isometry_warp : Isometry (warp f) :=
  (warpIso f).isometry_push (X := F V.Cut) (Y := F V.Cut)

@[simp] lemma dist_warp (x y : F V.Cut) : dist (warp f x) (warp f y) = dist x y :=
  (isometry_warp f).dist_eq ..

@[simp] lemma warp_zero : warp f 0 = 0 := (warpIso f).toPush.push_zero

@[simp] lemma size_warp (x : F V.Cut) : size (warp f x) = size x := by
  rw [size, size, ← warp_zero f, dist_warp, warp_zero]

@[simp] lemma pair_warp (x y : F V.Cut) : pair (warp f x) (warp f y) = pair x y := by
  simp [pair]

lemma warp_mono : Monotone (warp f) := (warpIso f).toPush.push_mono

lemma warp_cadd (x y : F V.Cut) :
    warp f (cadd x y) = cadd (warp f x) (warp f y) :=
  (warpIso f).embed.push_cadd ..


lemma warp_shift (x : F V.Cut) (s : ℝ) :
    warp f (shift x s) = shift (warp f x) s :=
  (warpIso f).toPush.push_shift ..

lemma warp_anchor (s : ℝ) : warp f (anchor s) = anchor s :=
  (warpIso f).toPush.push_anchor ..

lemma warp_clip (x : F V.Cut) (a b : ℝ) :
    warp f (clip x a b) = clip (warp f x) a b :=
  (warpIso f).toPush.push_clip ..

@[simp] lemma displ_warp (x y : F V.Cut) :
    displ (warp f x) (warp f y) = displ x y :=
  ((warpIso f).embed.displ_push x y).trans (by simp)

variable {f}

lemma cut_warp (hf : Bijective f) (x : F V.Cut) (t : ℝ) :
    cut (warp f x) t = f.map (cut x t) := by
  rw [cut_warpIso, warpIso, dite_eq_left hf, Hom.rIso_apply]

lemma warp_eq {x : F V.Cut} (h : ∀ t, f.Stable (cut x t)) : warp f x = x := by
  apply cut_ext
  intro t
  by_cases hf : Bijective f
  · rw [cut_warp hf, (h t).map_eq hf.1]
  · rw [cut_warpIso, warpIso, dite_eq_right hf, RIso.one_apply]

@[simp] lemma warp_one (x : F V.Cut) : warp 1 x = x := warp_eq fun _ => .one

lemma warp_mul {g : V ⟶ₒ V} (hf : Bijective f) (hg : Bijective g) (x : F V.Cut) :
    warp (f*g) x = warp f (warp g x) :=
  cut_ext fun _ => by rw [cut_warp hf, cut_warp hg, cut_warp, Hom.mul_map]; exact hf.comp hg

variable (f)

def unwarp : F V.Cut → F V.Cut := push (warpIso f).symm

@[simp] lemma unwarp_warp (x : F V.Cut) : unwarp f (warp f x) = x :=
  (warpIso f).symm_push_push (X := F V.Cut) (Y := F V.Cut) x

@[simp] lemma warp_unwarp (x : F V.Cut) : warp f (unwarp f x) = x :=
  (warpIso f).push_symm_push (Y := F V.Cut) (X := F V.Cut) x

lemma isometry_unwarp : Isometry (unwarp f) :=
  (warpIso f).symm.isometry_push (X := F V.Cut) (Y := F V.Cut)

@[simp] lemma dist_unwarp (x y : F V.Cut) : dist (unwarp f x) (unwarp f y) = dist x y :=
  (isometry_unwarp f).dist_eq ..

@[simp] lemma unwarp_zero : unwarp f 0 = 0 := (warpIso f).symm.toPush.push_zero

@[simp] lemma size_unwarp (x : F V.Cut) : size (unwarp f x) = size x := by
  rw [← size_warp f, warp_unwarp]

@[simp] lemma pair_unwarp (x y : F V.Cut) : pair (unwarp f x) (unwarp f y) = pair x y := by
  simp [pair]

lemma unwarp_mono : Monotone (unwarp f) := (warpIso f).symm.toPush.push_mono

lemma unwarp_cadd (x y : F V.Cut) :
    unwarp f (cadd x y) = cadd (unwarp f x) (unwarp f y) :=
  (warpIso f).symm.embed.push_cadd ..

lemma unwarp_shift (x : F V.Cut) (s : ℝ) :
    unwarp f (shift x s) = shift (unwarp f x) s :=
  (warpIso f).symm.toPush.push_shift ..

lemma unwarp_anchor (s : ℝ) : unwarp f (anchor s) = anchor s :=
  (warpIso f).symm.toPush.push_anchor ..

lemma unwarp_clip (x : F V.Cut) (a b : ℝ) :
    unwarp f (clip x a b) = clip (unwarp f x) a b :=
  (warpIso f).symm.toPush.push_clip ..

@[simp] lemma displ_unwarp (x y : F V.Cut) :
    displ (unwarp f x) (unwarp f y) = displ x y := by
  rw [← displ_warp f, warp_unwarp, warp_unwarp]

variable {f}

lemma cut_unwarp (hf : Bijective f) (x : F V.Cut) (t : ℝ) :
    cut (unwarp f x) t = f.comap (cut x t) := by
  rw [unwarp, (warpIso f).symm.toPush.cut_push, warpIso, dite_eq_left hf]
  rfl

lemma unwarp_eq {x : F V.Cut} (h : ∀ t, f.Stable (cut x t)) : unwarp f x = x :=
  (isometry_warp f).injective <| by rw [warp_unwarp, warp_eq h]

@[simp] lemma unwarp_one (x : F V.Cut) : unwarp 1 x = x := unwarp_eq fun _ => .one

lemma unwarp_mul {g : V ⟶ₒ V} (hf : Bijective f) (hg : Bijective g) (x : F V.Cut) :
    unwarp (f*g) x = unwarp g (unwarp f x) := by
  apply (isometry_warp (f*g)).injective
  rw [warp_unwarp, warp_mul hf hg, warp_unwarp, warp_unwarp]

end OAI.NumberTheory.ShaFiniteness

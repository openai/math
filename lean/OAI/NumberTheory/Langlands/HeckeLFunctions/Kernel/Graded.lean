module

public import OAI.NumberTheory.Langlands.CGrade.Grade
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Chart

/-!
# Legs identify the degree-wise pieces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

open PTensor

variable {U V W : Type}
  [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

namespace Legs

structure Presents (L : Legs U) (g : CGrade U) : Prop where
  low : g.height = 2
  left (d x) : L.p d (L.i d x) = x
  right (d x) : L.i d (L.p d x) = g.proj d.val x

variable {L : Legs U} {g : CGrade U}

lemma Presents.homog (h : L.Presents g) (d : Fin 3) (x) :
    g.Homog d.val (L.i d x) := by
  simpa only [← h.right d, h.left] using g.homog_proj d.val (L.i d x)

lemma Presents.proj (h : L.Presents g) (d) : L.proj d = g.proj d.val :=
  ContinuousLinearMap.ext (h.right d)


lemma Presents.split (h : L.Presents g) : L.Split where
  left_inv := h.left
  disjoint {d e} hne x := by
    have hi : Function.Injective (L.i e) := Function.LeftInverse.injective (h.left e)
    apply hi
    rw [h.right, (h.homog _ _).proj, ite_eq_right (by omega), map_zero]

end Legs

lemma small_induction {g : CGrade U} (hg : g.height = 2) {P : U → Prop} (x : U)
    (homog : ∀ (d : Fin 3) x, g.Homog d.val x → P x)
    (add : ∀ x y, P x → P y → P (x + y)) : P x :=
  g.induction x (fun i y hi hi' h =>
    homog ⟨i.toNat, by omega⟩ y (by simpa [hi] using h)) add

private lemma proj_two_box {g : CGrade U} {g' : CGrade V} {q : CGrade W}
    (hg : g.height = 2) (hg' : g'.height = 2)
    (f : V →L[ℂ] U →L[ℂ] W)
    (hf : ∀ i j y x, g'.Homog i y → g.Homog j x → q.Homog (i+j) (f y x))
    (y x) :
    q.proj 2 (f y x) = ∑ d : Fin 3, f (g'.proj d.rev.val y) (g.proj d.val x) := by
  induction y using small_induction hg' with
  | add => simp_all only [map_add, add_apply, Finset.sum_add_distrib]
  | homog i y hy =>
    induction x using small_induction hg with
    | add => simp_all only [map_add, Finset.sum_add_distrib]
    | homog j x hx =>
      rw [Finset.sum_eq_single j, hx.proj_self, hy.proj, (hf _ _ _ _ hy hx).proj]
      · have h : (2:ℤ) = i.val + (j.val:ℤ) ↔ (j.rev.val:ℤ) = i.val := by
          simp only [Fin.val_rev]
          omega
        simp only [h]
        split
        · rfl
        · simp
      · intro d _ hd
        rw [hx.proj, ite_eq_right (by omega), map_zero]
      · simp

lemma Chart.proj_two {g : CGrade U} {g' : CGrade V} {q : CGrade W} (C : Chart U V W)
    {r : Legs U} {s : Legs V} (hr : r.Presents g) (hs : s.Presents g')
    (hf : ∀ i j y x, g'.Homog i y → g.Homog j x → q.Homog (i+j) (C.cross y x))
    (w : W) :
    q.proj 2 w = C.box (∑ d : Fin 3, map (s.proj d.rev) (r.proj d) (C.box.symm w)) := by
  obtain ⟨w,rfl⟩ := C.box.surjective w
  simp_rw [ContinuousLinearEquiv.symm_apply_apply, hr.proj, hs.proj]
  induction w using PTensor.induction_on with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add a b ha hb => simp [ha,hb,Finset.sum_add_distrib]
  | tmul y x =>
    simp_rw [map_tmul, map_sum]
    let f := (ContinuousLinearMap.compL ℂ _ _ _ C.box.toContinuousLinearMap).comp (tmul ℂ)
    exact proj_two_box hr.low hs.low f hf y x

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

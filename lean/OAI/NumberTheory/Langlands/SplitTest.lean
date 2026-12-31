module

public import OAI.NumberTheory.Langlands.EntropySplit
public import OAI.NumberTheory.Langlands.EN.CapBasic

/-!
# Split projection with tests

See `Wflag:lem:EN1-projection` (ii). In fact this follows from (i) alone:
split *after* adjoining the spectator and grouping, then use contraction.
Same proof works for grading.
-/

public section

namespace OAI.NumberTheory.Langlands.Lab.Gate

variable {K : LabelKit} (A B C : Lab K)

/-- Swap the last two factors, using left associated products. -/
@[expose]
def swap23 : Gate ((A.prod B).prod C) ((A.prod C).prod B) :=
  ((swap ..).trans (assoc ..).symm).trans ((swap ..).prod (.refl _))

@[simp] lemma swap23_apply (x : (A.prod B).prod C) :
    swap23 A B C x = ((x.1.1,x.2),x.1.2) := rfl

@[simp] lemma swap23_symm : (swap23 A B C).symm = swap23 A C B := rfl

end OAI.NumberTheory.Langlands.Lab.Gate

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit} {G : Geo K}

/-- A nonexpanding natural retraction onto split pairs respecting
grouped products. -/
structure SplitRetraction
    (F : ∀ {A B : Lab K}, State G (A.prod B) → State G A × State G B) : Prop where
  tens {A B : Lab K} (a : State G A) (b : State G B) : F (a ⊗ₑ b) = (a,b)
  prod {A B C D : Lab K} (e : Gate A C) (f : Gate B D) (x : State G (A.prod B)) :
    F (push (e.prod f) x) = (push e (F x).1, push f (F x).2)
  dist_le {A B : Lab K} (x y : State G (A.prod B)) :
    dist ((F x).1 ⊗ₑ (F x).2) ((F y).1 ⊗ₑ (F y).2) ≤ dist x y
  grouped {A B C D : Lab K} (x : State G (A.prod B)) (y : State G (C.prod D)) :
    F (push (.shuffle A B C D) (x ⊗ₑ y)) =
      ((F x).1 ⊗ₑ (F y).1, (F x).2 ⊗ₑ (F y).2)

lemma splitRetraction_split (G : Geo K) [Split G] : SplitRetraction (G := G) split :=
  ⟨split_tens, split_push_prod, dist_splitProj_le, Split.grouped⟩

namespace SplitRetraction

variable {F : ∀ {A B : Lab K}, State G (A.prod B) → State G A × State G B}
  (h : SplitRetraction F) {A B C D : Lab K} (x : State G (A.prod B)) (y : State G C)

include h

lemma append_snd :
    F (push (.assoc A B C) (x ⊗ₑ y)) = ((F x).1, (F x).2 ⊗ₑ y) := by
  have e : Gate.assoc A B C =
      (((Gate.refl _).prod (Gate.unitProd C).symm).trans (.shuffle ..)).trans
        ((Gate.prodUnit A).prod (.refl _)) := Gate.ext fun _ => rfl
  rw [e, push_trans, h.prod, push_trans, push_prod, push_refl, push_unitProd_symm, h.grouped,
    h.tens]
  simp only [push_prodUnit, push_refl]

lemma prepend_fst :
    F (push (Gate.assoc C A B).symm (y ⊗ₑ x)) = (y ⊗ₑ (F x).1, (F x).2) := by
  have e : (Gate.assoc C A B).symm =
      (((Gate.prodUnit C).symm.prod (.refl _)).trans (.shuffle ..)).trans
        ((Gate.refl _).prod (.unitProd B)) := Gate.ext fun _ => rfl
  rw [e, push_trans, h.prod, push_trans, push_prod, push_refl, push_prodUnit_symm, h.grouped,
    h.tens]
  simp only [push_unitProd, push_refl]

lemma prepend_snd :
    F (push (.swap12 C A B) (y ⊗ₑ x)) = ((F x).1, y ⊗ₑ (F x).2) := by
  have e : Gate.swap12 C A B =
      ((Gate.swap ..).trans (.assoc ..)).trans
        ((Gate.refl _).prod (.swap ..)) := Gate.ext fun _ => rfl
  rw [e, push_trans, h.prod, push_trans, push_swap, h.append_snd]
  simp only [push_refl, push_swap]

lemma displacement_le (e : Gate A A) (f : Gate B B) :
    displacement (e.prod f) ((F x).1 ⊗ₑ (F x).2) ≤ displacement (e.prod f) x := by
  have hd := h.dist_le (push (e.prod f) x) x
  rw [h.prod] at hd
  unfold displacement
  rw [push_prod]
  exact hd

lemma disp_fst_le (e : Gate A A) :
    displacement e (F x).1 ≤ displacement (e.prod (.refl _)) x := by
  simpa only [displacement_prod_refl] using h.displacement_le x e (.refl _)

lemma disp_snd_le (e : Gate B B) :
    displacement e (F x).2 ≤ displacement ((Gate.refl _).prod e) x := by
  simpa only [displacement_refl_prod] using h.displacement_le x (.refl _) e

lemma disp_prepend_fst_le (e : Gate (C.prod A) (C.prod A))
    (g : Gate (C.prod (A.prod B)) (C.prod (A.prod B)))
    (he : ∀ c a b, g (c,a,b) = ((e (c,a)).1, (e (c,a)).2, b)) :
    displacement e (y ⊗ₑ (F x).1) ≤ displacement g (y ⊗ₑ x) := by
  have hd := h.disp_fst_le (push (Gate.assoc ..).symm (y ⊗ₑ x)) e
  rw [h.prepend_fst] at hd
  refine hd.trans_eq ((Carries.of_push _ _).displacement_eq ?_).symm
  rintro ⟨c,a,b⟩
  rw [he]
  rfl

lemma disp_prepend_snd_le (e : Gate (C.prod B) (C.prod B))
    (g : Gate (C.prod (A.prod B)) (C.prod (A.prod B)))
    (he : ∀ c a b, g (c,a,b) = ((e (c,b)).1, a, (e (c,b)).2)) :
    displacement e (y ⊗ₑ (F x).2) ≤ displacement g (y ⊗ₑ x) := by
  have hd := h.disp_snd_le (push (.swap12 ..) (y ⊗ₑ x)) e
  rw [h.prepend_snd] at hd
  refine hd.trans_eq ((Carries.of_push _ _).displacement_eq ?_).symm
  rintro ⟨c,a,b⟩
  rw [he]
  rfl

lemma disp_append_snd_le (e : Gate (B.prod C) (B.prod C))
    (g : Gate ((A.prod B).prod C) ((A.prod B).prod C))
    (he : ∀ a b c, g ((a,b),c) = ((a,(e (b,c)).1), (e (b,c)).2)) :
    displacement e ((F x).2 ⊗ₑ y) ≤ displacement g (x ⊗ₑ y) := by
  have hd := h.disp_snd_le (push (.assoc ..) (x ⊗ₑ y)) e
  rw [h.append_snd] at hd
  refine hd.trans_eq ((Carries.of_push _ _).displacement_eq ?_).symm
  rintro ⟨⟨a,b⟩,c⟩
  rw [he]
  rfl

lemma append_fst :
    F (push (.swap23 A B C) (x ⊗ₑ y)) = ((F x).1 ⊗ₑ y, (F x).2) := by
  rw [Gate.swap23, push_trans, h.prod, push_trans, push_swap, h.prepend_fst]
  simp only [push_refl, push_swap]

lemma disp_append_fst_le (e : Gate (A.prod C) (A.prod C))
    (g : Gate ((A.prod B).prod C) ((A.prod B).prod C))
    (he : ∀ a b c, g ((a,b),c) = (((e (a,c)).1,b), (e (a,c)).2)) :
    displacement e ((F x).1 ⊗ₑ y) ≤ displacement g (x ⊗ₑ y) := by
  have hd := h.disp_fst_le (push (.swap23 ..) (x ⊗ₑ y)) e
  rw [h.append_fst] at hd
  refine hd.trans_eq ((Carries.of_push _ _).displacement_eq ?_).symm
  rintro ⟨⟨a,b⟩,c⟩
  rw [he]
  rfl

variable {x} {T : ALab K} {t : ℝ} {z : State G T.lab}

lemma test_fst (x : State G (A.prod B)) (T : ALab K) (f : Map A T.lab) (z : State G T.lab) :
    disp T f (F x).1 z ≤ disp T (f.comp (.fst ..)) x z :=
  h.disp_append_fst_le x z _ _ fun _ _ _ => rfl

lemma emit_fst (f : Map A T.lab) (hx : Emit T (f.comp (.fst ..)) x z) :
    Emit T f (F x).1 z :=
  disp_eq_zero.mp (le_antisymm ((h.test_fst ..).trans_eq hx.disp_zero) (disp_nonneg ..))

lemma low_fst (f : Map A T.lab) (hx : Low T (f.comp (.fst ..)) x t) :
    Low T f (F x).1 t :=
  h.emit_fst f hx

lemma high_fst {s : Shift A T} (hx : High (s.onFst _) x t) :
    High s (F x).1 t := by
  rw [High, ← displacement_eq_zero] at hx ⊢
  exact le_antisymm ((h.disp_prepend_fst_le x _ _ _ (fun _ _ _ => rfl)).trans_eq hx)
    (displacement_nonneg ..)

lemma test_snd (x : State G (A.prod B)) (T : ALab K) (f : Map B T.lab) (z : State G T.lab) :
    disp T f (F x).2 z ≤ disp T (f.comp (.snd ..)) x z :=
  h.disp_append_snd_le x z _ _ fun _ _ _ => rfl

lemma emit_snd (f : Map B T.lab) (hx : Emit T (f.comp (.snd ..)) x z) :
    Emit T f (F x).2 z :=
  disp_eq_zero.mp (le_antisymm ((h.test_snd ..).trans_eq hx.disp_zero) (disp_nonneg ..))

lemma low_snd (f : Map B T.lab) (hx : Low T (f.comp (.snd ..)) x t) :
    Low T f (F x).2 t :=
  h.emit_snd f hx

lemma high_snd {s : Shift B T} (hx : High (s.onSnd _) x t) :
    High s (F x).2 t := by
  rw [High, ← displacement_eq_zero] at hx ⊢
  exact le_antisymm ((h.disp_prepend_snd_le x _ _ _ (fun _ _ _ => rfl)).trans_eq hx)
    (displacement_nonneg ..)

end SplitRetraction
end OAI.NumberTheory.Langlands.EN

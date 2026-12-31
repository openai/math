module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Basic
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Using a reading by changing another value
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN

variable {G : Geo finiteKit} {X Y Z : L} {A C : AL}
  {p : Em G A} {q : Em G C} {x : State G X} {y : State G Y} {z : State G Z}

lemma sees_fst {f} : Sees p (x ⊗ₑ y) (fun a => f a.1) ↔ Sees p x f := by
  rw [sees_iff,sees_iff,miss_tens_fst]

lemma sees_snd {f} : Sees p (x ⊗ₑ y) (fun a => f a.2) ↔ Sees p y f := by
  rw [sees_iff,sees_iff,miss_tens_snd]

lemma sees_push (e : Lab.Gate X Y) {f} :
    Sees p (push e x) f ↔ Sees p x (f ∘ e) := by
  rw [sees_iff,sees_iff,miss_push]

lemma Sees.suffix {f} (h : Sees p (y ⊗ₑ z) f) (x : State G X) :
    Sees p ((x ⊗ₑ y) ⊗ₑ z) (fun a => f (a.1.2,a.2)) := by
  have e := h.snd x
  rw [← push_assoc,sees_push] at e
  exact e

lemma Sees.feed {f g} (h : Sees p x f) (k : Sees q (x ⊗ₑ p.state) g) :
    Sees q (x ⊗ₑ p.state) (fun a => g (a.1,a.2 + f a.1)) :=
  (sees_push (f := g) (shear A ⟨f,True.intro⟩)).mp
    ((show push (shear A ⟨f,True.intro⟩) (x ⊗ₑ p.state) = _ from h).symm ▸ k)

lemma Sees.diff_feed {f g} (h : Sees p x f) (k : Sees q (x ⊗ₑ p.state) g)
    {e : X → C} (he : ∀ a b, g (a,b + f a) - g (a,b) = e a) :
    Sees q x e := by
  refine sees_fst (y := p.state) |>.mp ?_
  simpa only [show ∀ a, g (a.1,a.2 + f a.1) - g a = e a.1 from fun a => he ..]
    using (h.feed k).sub k

end OAI.NumberTheory.Langlands.WeightMonodromy.MT


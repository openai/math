module

public import OAI.NumberTheory.Langlands.AG.SpaceBasic

/-!
# Pointwise criterion for pullback squares
-/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Space

variable {k : Type} [CommRing k] {P X Y Z : Space k} {A : CommAlgCat.{0} k}
variable {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

lemma isPullback_of_app
    (comm : p ≫ f = q ≫ g)
    (ext : ∀ ⦃A⦄ ⦃a b : P A⦄, p.app a = p.app b → q.app a = q.app b → a = b)
    (lift : ∀ ⦃A⦄ (x : X A) (y : Y A), f.app x = g.app y →
      ∃ a : P A, p.app a = x ∧ q.app a = y) :
    IsPullback p q f g := by
  refine .mk' comm ?_ ?_
  · intro T a b h h'
    exact hom_ext fun _ t ↦ ext (congrArg (·.app t) h) (congrArg (·.app t) h')
  · intro T a b h
    have H {A} (t : T A) := lift (a.app t) (b.app t) (congrArg (·.app t) h)
    choose c hc₁ hc₂ using @H
    refine ⟨⟨c, fun φ t ↦ ?_⟩, hom_ext @hc₁, hom_ext @hc₂⟩
    exact ext (by simp [hc₁]) (by simp [hc₂])

variable (h : IsPullback p q f g)
include h

lemma _root_.OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.app_ext {a b : P A}
    (hp : p.app a = p.app b) (hq : q.app a = q.app b) : a = b :=
  (pointEquiv P A).injective (h.hom_ext (by simp [ofPoint_comp, hp])
    (by simp [ofPoint_comp, hq]))

lemma _root_.OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.exists_app (x : X A) (y : Y A)
    (eq : f.app x = g.app y) :
    ∃ a : P A, p.app a = x ∧ q.app a = y := by
  have e : ofPoint x ≫ f = ofPoint y ≫ g := by simp [ofPoint_comp, eq]
  refine ⟨(h.lift _ _ e).app (𝟙 A), ?_, ?_⟩
  · erw [← comp_app, h.lift_fst, ofPoint_id]
  · erw [← comp_app, h.lift_snd, ofPoint_id]

lemma _root_.OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.w_app (a : P A) :
    f.app (p.app a) = g.app (q.app a) :=
  congrArg (·.app a) h.w

end OAI.NumberTheory.Langlands.AG.Space

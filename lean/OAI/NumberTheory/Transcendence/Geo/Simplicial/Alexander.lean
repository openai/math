module

public import OAI.NumberTheory.Transcendence.Geo.Simplicial.Shuffle
public import OAI.NumberTheory.Transcendence.Geo.Cx.SemiBase

/-!
# Alexander-Whitney boundary formula in SimplexCategory
-/

public section
open CategoryTheory Simplicial SimplexCategory

namespace OAI.NumberTheory.Transcendence.SC
open Cx

variable {a b n : ℕ}

lemma incl_front (h : a+b=n) : Semi.incl (Semi.front h) = front h := by
  ext i
  exact Semi.val_front h i

lemma incl_back (h : a+b=n) : Semi.incl (Semi.back h) = back h := by
  ext i
  exact Semi.val_back h i

lemma alt_aw {A : Type*} [AddCommGroup A]
    (h : a+b=n) (ha : a+1+b=n+1) (hb : a+(b+1)=n+1)
    (φ : (⦋a⦌ ⟶ ⦋n+1⦌) → (⦋b⦌ ⟶ ⦋n+1⦌) → A) :
    Semi.alt (fun i => φ (front h ≫ δ i) (back h ≫ δ i)) =
      Semi.alt (fun i => φ (δ i ≫ front ha) (back ha)) +
      sign a • Semi.alt (fun i => φ (front hb) (δ i ≫ back hb)) := by
  simpa only [Semi.incl_comp, Semi.incl_δ, incl_front, incl_back] using
    Semi.alt_aw h ha hb fun f g => φ (Semi.incl f) (Semi.incl g)

end OAI.NumberTheory.Transcendence.SC

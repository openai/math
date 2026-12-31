module

public import OAI.NumberTheory.Langlands.Price.Display

/-!
# Pullback of prices along conservative functors with cut lifting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory

variable {C D : TriCat.{0}} {P : Price D} {F : C ⥤ D}

/-- If every object's cut triangle lifts (as a cut triangle), a conservative exact
functor pulls back the price. Orthogonality upstairs follows by cutting the fiber. -/
lemma restricts_of_cut (hf : TriCat.Exact F) [F.ReflectsIsomorphisms]
    (cut : ∀ (p : ℝ) (X : C),
      ∃ A B, P.High p (F.obj A) ∧ P.Low p (F.obj B) ∧ C.ext A X B) :
    P.Restricts F where
  exact := hf
  cut := cut
  orth := by
    intro p X Y hx hy f
    obtain ⟨K,k,t⟩ := C.fiber f
    obtain ⟨A,B,ha,hb,a,b,u⟩ := cut p K
    obtain ⟨S,s,v⟩ := C.cone (a ≫ k)
    have : IsIso (F.map (a ≫ k)) :=
      (hf v).iso₁ <| P.isZero
        (P.high_right (hf v).ext hx ha (le_add_of_nonneg_right zero_le_one))
        (P.low_ext ((u.oct_ext t v).map hf) hb hy)
    have : IsIso (a ≫ k) := isIso_of_reflects_iso _ F
    rw [← cancel_epi (a ≫ k), Category.assoc, t.comp, Limits.comp_zero, Limits.comp_zero]

end OAI.NumberTheory.Langlands.Price

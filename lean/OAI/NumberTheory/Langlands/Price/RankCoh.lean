module

public import OAI.NumberTheory.Langlands.Price.Hrank
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Arrow rank via cohomology -/

public section

namespace OAI.NumberTheory.Langlands.Price
open CategoryTheory
open scoped Ac

variable {C : TriCat.{0}} (P : Price C) (p : ℝ) {X Y : C}

/-- The arrow rank defined at the triangulated level agrees with the rank
of the induced map on cohomology. -/
lemma rk_Hmap (f : X ⟶ Y) :
    (P.sine p).rk (P.Hmap p f) = P.rk p f := by
  exact P.sine_rk_Hmap p f

lemma rk_add_le (f g : X ⟶ Y) :
    P.rk p (f + g) ≤ P.rk p f + P.rk p g := by
  rw [← rk_Hmap,← rk_Hmap,← rk_Hmap,Cuts.Hmap_add]
  exact (P.sine p).rk_add_le ..

lemma rk_unheart {A B : P.heart p} (f : Mor A B) :
    P.rk p f.unheart = (P.sine p).rk f := by
  exact (P.sine_rk p f).symm

end OAI.NumberTheory.Langlands.Price

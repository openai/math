/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Compass.Trim
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Hold

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {s t : Slot} {a b : Mode}

variable {J : NSA.Obj.{0}}
variable (f : J ⟶ᵢ z.k.Gal ⟶ᵢ z.k.K) (l : z.L ⟶ᵢ J) (k : z.L ⟶ᵢ fixed ℤ)
variable (hp : z.Has p) (hs : z.Live s)

section
include hp hs

lemma plot_trim :
    z.Cruise (z.sail s s p .sep .sep (z.trim s p f l k)) (z.trim s p f l k) :=
  z.plot_sail hp hs hs z.valid_sep z.valid_sep (z.trim_preserves ..)

lemma bij_trim : (z.sail s s p .sep .sep (z.trim s p f l k)).Bijective := by
  have g := z.plot_trim f l k hp hs
  have h := z.plot_trim f l (z.antiskew k) hp hs
  have m := (z.model_hull hp hs z.valid_sep).idPlot
  have c := (g.comp h).eq m (z.trim_cancel ..)
  have e := z.trim_cancel f l (z.antiskew k) s p
  rw [show z.antiskew (z.antiskew k) = k by standardize; simp] at e
  apply Hom.bijective_of_inverse (z.sail s s p .sep .sep (z.trim s p f l (z.antiskew k)))
  · intro; rw [← Hom.comp_apply,(h.comp g).eq m e,Hom.id_apply]
  · intro; rw [← Hom.comp_apply,c,Hom.id_apply]

end

open Classical in
/-- Gauge correction on separated mode. -/
def trueGlass (s : Slot) (p : HPrime) {J : NSA.Obj.{0}}
    (f : J ⟶ᵢ z.k.Gal ⟶ᵢ z.k.K) (l : z.L ⟶ᵢ J) (k : z.L ⟶ᵢ fixed ℤ) :
    (z.hull s p .sep).obj.Aut :=
  if h : z.Live s ∧ z.Has p then ⟨_,z.bij_trim f l k h.2 h.1⟩ else .refl _

include hp hs

lemma plot_trueGlass :
    z.Cruise (z.trueGlass s p f l k).hom (z.trim s p f l k) := by
  rw [trueGlass,dite_eq_left (And.intro hs hp)]
  exact z.plot_trim f l k hp hs

lemma fix_true {U L} (m : Marks (z.hull s p .sep) U L) (d : z.stern s .sep ≤ L)
    (h : (z.trim s p f l k).Sends L L) :
    (z.trueGlass s p f l k).hom.image U = U :=
  HX.Obj.Sub.eq_of_le_of_dim_ge ((z.plot_trueGlass f l k hp hs).paints.maps m m d h)
    ((z.trueGlass s p f l k).dim_image U).ge

lemma true_canon :
    (z.trueGlass s p f l k).hom.image (z.carry s p .canon .sep 1).range =
      (z.carry s p .canon .sep 1).range := by
  refine z.fix_true f l k hp hs (z.carry_one_range hp hs z.valid_canon z.valid_sep ?_)
    (z.stern_top hp hs z.valid_sep z.valid_canon)
    ((Wind.sends ..).mpr (z.trim_preserves ..))
  exact z.visa_one (by standardize; decide) (z.berth_shape (by standardize; decide) (by standardize; decide) _)

end Boat
end OAI.NumberTheory.RankCircuits.Square

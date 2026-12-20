/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Hoist

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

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

/-- Tray inside double slot. -/
def basket (s p q a) :=
  tile (z.hull₂ s p) (z.winch (p := p) q ◃ z.bowtop s (z.stow a))

abbrev basketStage (s p q a) := (z.hull₂ s p).sub (z.basket s p q a)

@[legal] theorem legal_basket : Legal z.basket := by unfold basket; legal
@[legal] theorem legal_basketStage : Legal z.basketStage := by unfold basketStage; legal

variable {q : ℕˢ}
variable (hp : z.Has p) (hs : z.Live s)

include hp hs

lemma marks_basket_aux (l : z.baseboard s ≤ z.winch (p := p) q ◃ z.bowtop s (z.stow a)) :
    Marks (z.hull₂ s p) (z.basket s p q a) (z.winch (p := p) q ◃ z.bowtop s (z.stow a)) :=
  (z.model_hull₂ hp hs).marks l

lemma model_basket_aux
    (l : z.baseboard s ≤ z.winch (p := p) q ◃ z.bowtop s (z.stow a))
    (u : z.winch (p := p) q ◃ z.bowtop s (z.stow a) ≤ z.plain s) :
    Model (z.basketStage s p q a) (z.baseboard s)
      (z.winch (p := p) q ◃ z.bowtop s (z.stow a)) :=
  (z.model_hull₂ hp hs).sub (z.marks_basket_aux hp hs l) l u

variable (hq : z.Seat q)
include hq

lemma model_basket_any (a) :
    Model (z.basketStage s p q a) (z.baseboard s)
      (z.winch (p := p) q ◃ z.bowtop s (z.stow a)) :=
  let h := z.stirs hp hs hq (z.light_stow a)
  z.model_basket_aux hp hs h.base h.safe

lemma roll_basket (a) : (z.hull₂ s p).obj.rollIm z.B ≤ z.basket s p q a :=
  let h := z.stirs hp hs hq (z.light_stow a)
  ((z.model_hull₂ hp hs).wind (z.plays_bar p)).le
    (z.marks_basket_aux hp hs h.base) (sup_le h.base h.roll)

lemma marks_basket (ha : z.Valid a) :
    Marks (z.hull₂ s p) (z.basket s p q a) (z.winch (p := p) q ◃ z.bowtop s a) := by
  have := z.marks_basket_aux hp hs (z.stirs hp hs hq (z.light_stow a)).base
  rwa [z.stow_valid ha] at this

open Classical in
lemma basket_dim (ha : z.Valid a) :
    (z.basket s p q a).dim / z.unit = 3*z.B/2*z.G.res s.mu + z.wharf s p a -
      (if p = z.q then z.G.res (z.fare z.q q * s.nu) else 0) := by
  have := (z.model_basket_any hp hs hq a).size
  rw [z.stow_valid ha] at this
  exact Scale.R.eq_iff.mpr (this.trans (z.hoist_size hp hs hq ha))

lemma basket_unwind :
    z.basket s p q (z.unwind p q .canon) = (z.hull₂ s p).obj.rollIm (z.B/2) := by
  have d := z.marks_basket hp hs hq (z.valid_unwind' (p := p) hq z.valid_canon)
  rw [winch_bowtop,rewind_unwind] at d
  have r := (z.model_hull₂ hp hs).wind (z.plays_film p)
  rw [sup_of_le_right (z.stroke_anti (by norm_num) _)] at r
  exact d.eq r

omit hp hs hq

/-- Pour to single slot. -/
def drain (s p q a) : (z.basket s p q a).obj ⟶ₕ (z.hull s p a).obj :=
  render
    (z.Live s ∧ z.baseboard s ≤ z.winch (p := p) q ◃ z.bowtop s (z.stow a) ∧
      z.winch (p := p) q ◃ z.bowtop s (z.stow a) ≤ z.plain s)
    (z.basketStage s p q a) _ _ _ _ _ (z.winch q)⁻¹.pen
    (fun h hp => ⟨(z.model_basket_aux hp h.1 h.2.1 h.2.2).fits,z.model_hull_any hp h.1 a⟩)

@[legal] theorem legal_drain : Legal z.drain := by unfold drain; legal

include hp hs hq

lemma plot_drain_any (a) :
    Plot (z.basketStage s p q a) (z.hull s p a) (z.drain s p q a)
      (z.baseboard s) (z.winch q ◃ z.bowtop s (z.stow a))
      (z.stern s (z.stow a)) (z.bowtop s (z.stow a)) (z.winch (p := p) q)⁻¹.pen := by
  have h := z.stirs hp hs hq (z.light_stow a)
  exact plot_render ⟨hs,h.base,h.safe⟩ hp
    ((Rod.send_iff _).mp ((Wind.le_right ..).mp h.deep))
    ((Rod.send_iff _).mp (Wind.inv ..).le)

lemma plot_drain (ha : z.Valid a) :
    Plot (z.basketStage s p q a) (z.hull s p a) (z.drain s p q a)
      (z.baseboard s) (z.winch q ◃ z.bowtop s a)
      (z.stern s a) (z.bowtop s a) (z.winch (p := p) q)⁻¹.pen := by
  have := z.plot_drain_any hp hs hq a
  rwa [z.stow_valid ha] at this

lemma drain_surj (a) : (z.drain s p q a).Surjective := by
  refine (z.plot_drain_any hp hs hq a).surj (z.model_basket_any hp hs hq a)
    (z.model_hull_any hp hs a) ?_
  rw [Wind.send,Wind.inv]; exact le_sup_right

lemma drain_ker (a) : (z.drain s p q a).ker = (z.basket s p q a).obj.rollIm z.B := by
  have k := (z.plot_drain_any hp hs hq a).ker
  rw [Wind.pull,inv_inv] at k
  have r := (z.model_basket_any hp hs hq a).wind (z.plays_bar p)
  rw [Wind.swap,bowtop,stroke_four_two,sup_of_le_right (z.stirs hp hs hq (z.light_stow a)).deep] at r
  exact k.eq r

end Boat
end OAI.NumberTheory.RankCircuits.Square

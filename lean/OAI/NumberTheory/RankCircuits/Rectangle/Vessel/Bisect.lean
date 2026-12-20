/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Bars
public import OAI.NumberTheory.RankCircuits.HX.BarDepth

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

open HX.Obj
variable {o : Obs z.G} {x y : z.Bit o}
variable {z} {X Y Z : z.Stage} {K L M N P Q : z.soil p}

namespace Model
variable (h : Model X K L) {B a : z.G.R}
include h

lemma bisect (pos : 0 < B)
    {i} (plays : z.Plays (p := p) (z.rhythm (i+i)) B)
    (half : z.Plays (p := p) (z.rhythm i) (B/2))
    (k : z.stroke (i+i) ◃ L = K)
    (len : X.dim = B * a) : X.obj.Free B a := by
  refine Sub.free_of_one len ?_ (s := B/2) (by cash) (by cash) ?_
  · have e := h.wind plays
    rw [← stroke,k,sup_idem] at e
    exact e.eq h.marks_bot
  change _ ≤ (X.obj.rollIm (B/2)).dim
  rw [stroke_add,Wind.mul] at k
  have hi := z.gust_le (z.rhythm i) L
  have lo := k.ge.trans (z.gust_le ..)
  have d := h.wind half
  rw [sup_of_le_right lo] at d
  have m := h.size
  rw [← z.vol_add h.link lo hi, ← k,(z.stroke i).vol] at m
  have g := h.dim d lo hi
  rw [←k,(z.stroke i).vol] at g
  have : X.dim = (X.obj.rollIm (B/2)).dim + (X.obj.rollIm (B/2)).dim := by
    rw [← div_left_inj' z.unit_pos.ne',add_div]
    rtrop only [m,g]
  linarith

lemma free_four (k : z.stroke 4 ◃ L = K) (len : X.dim = z.B * a) : X.obj.Free z.B a :=
  h.bisect (by rtrop)
    (by norm_num; exact z.plays_bar p)
    (z.plays_film p) (by norm_num; exact k) len

lemma free_eight (k : z.stroke 8 ◃ L = K)
    (len : X.dim = (2*z.B) * a) : X.obj.Free (2*z.B) a :=
  h.bisect (i := 4) (by rtrop)
    (by norm_num; exact z.plays_full p)
    (by rw [show 2*z.B/2 = z.B by ring]; exact z.plays_bar p)
    (by norm_num; exact k) len

end Model

end Boat
end OAI.NumberTheory.RankCircuits.Square

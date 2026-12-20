/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.MarksRoll
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Gust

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

lemma plays_film (p) : z.Plays (p := p) (z.rhythm 2) (z.B/2) := by
  rw [show z.B/2 = z.G.res (z.bar/2) by rtrop]
  exact z.plays_of_beats (z.beats_film p) (by trop)

lemma plays_bar (p) : z.Plays (p := p) (z.rhythm 4) z.B :=
  z.plays_of_beats (z.beats_bar p) (by trop)

lemma plays_full (p) : z.Plays (p := p) (z.rhythm 8) (2*z.B) := by
  rw [show 2*z.B = z.G.res (2*z.bar) by rtrop]
  exact z.plays_of_beats (z.beats_full p) (by trop)

variable {z} {K L : z.soil p} {X : z.Stage} {t : z.G.R} {d : z.Pulse p}

lemma Model.wind (h : Model X K L) (hd : z.Plays d t) :
    Marks X (X.obj.rollIm t) (K ⊔ z.gust d ◃ L) := by
  rw [Wind.blow,gust_pen]; exact h.rollIm hd

end Boat
end OAI.NumberTheory.RankCircuits.Square

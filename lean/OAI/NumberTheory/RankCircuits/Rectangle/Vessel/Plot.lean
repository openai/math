/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Ink
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Draw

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

/-- Coordinate calculus. -/
structure Plot (X Y : z.Stage) (f : X.obj ⟶ₕ Y.obj) (K L M N : z.soil p) (r : z.Pen p) :
    Prop where
  paints : Paints X Y f M r
  source : Fits X K L
  target : Fits Y M N
  low : r.Sends K M
  high : r.Sends L N

variable {f g : X.obj ⟶ₕ Y.obj} {r s : z.Pen p}

lemma plot_render {flag : Prop} {ok}
    (on : flag) (hp : z.Has p) (low : r.Sends K M) (high : r.Sends L N) :
    Plot X Y (render flag X Y K L M N r ok) K L M N r :=
  ⟨paints_render on hp low high, (ok on hp).1, (ok on hp).2.fits,low,high⟩

lemma Fits.idPlot (h : Fits X K L) :
    Plot X X (Hom.id _) K L K L 1 :=
  ⟨h.paints_id,h,h,Rod.sends_one.mpr le_rfl,Rod.sends_one.mpr le_rfl⟩

namespace Plot
variable (h : Plot X Y f K L M N r)
include h

lemma comp {g : Z.obj ⟶ₕ X.obj} (k : Plot Z X g P Q K L s) :
    Plot Z Y (f.comp g) P Q M N (r*s) :=
  ⟨h.paints.comp k.paints h.low,k.source,h.target,h.low.mul k.low,h.high.mul k.high⟩

lemma add (k : Plot X Y g K L M N s) :
    Plot X Y (f+g) K L M N (r+s) :=
  ⟨h.paints.add k.paints h.target,h.source,h.target,h.low.add k.low,h.high.add k.high⟩

lemma eq (k : Plot X Y g K L M N s) (e : r = s) : f = g :=
  h.paints.eq_same k.paints h.target e

lemma eq_of (k : Plot X Y g K L M N s) (e : (r-s).Sends L M) : f = g :=
  h.paints.eq_of k.paints h.source h.target e

lemma range (source : Model X K L) (target : Model Y M N) :
    Marks Y f.range (M ⊔ r.send L) :=
  h.paints.range source target h.low h.high

lemma surj (source : Model X K L) (target : Model Y M N) (onto : N ≤ M ⊔ r.send L) :
    f.Surjective :=
  h.paints.surj source target h.low h.high onto

lemma congr (e : (r-s).Sends L M) : Plot X Y f K L M N s :=
  ⟨h.paints.congr h.source e,h.source,h.target,by
     have := h.low.sub (e.on h.source.le); rwa [show r-(r-s)=s by standardize; exact sub_sub_cancel r s] at this, by
     have := h.high.sub (e.to h.target.le); rwa [show r-(r-s)=s by standardize; exact sub_sub_cancel r s] at this⟩

lemma ker : Marks X f.ker (r.pull M) := h.paints.ker h.target

end Plot

end Boat
end OAI.NumberTheory.RankCircuits.Square

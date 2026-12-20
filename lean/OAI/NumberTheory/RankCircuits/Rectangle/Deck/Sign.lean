/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Paints
public import OAI.NumberTheory.RankCircuits.Rectangle.Slice
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Nib
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Spool
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.BowGrid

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

variable {f : X.obj ⟶ₕ Y.obj} {U : X.Sub} {V : Y.Sub} {r : z.Pen p}

lemma Paints.subMap (h : Paints X Y f N r) (l : f.image U ≤ V) :
    Paints (X.sub U) (Y.sub V) (f.subMap U V l) N r := by
  intro _ x y hx hy e
  exact h (hx := U.hi hx) (hy := V.hi hy) (show f (X.view x _) = Y.view y _ from calc
    _ = f (U.inc (U.obj.view x hx)) := congrArg _ (U.inc_view x hx).symm
    _ = V.inc _ := (f.inc_subMap U V l _).symm
    _ = V.inc _ := congrArg _ e
    _ = _ := V.inc_view y hy)

lemma Paints.quoMap (h : Paints X Y f N r) (l : f.image U ≤ V)
    (target : Fits (Y.quo V) N P) :
    Paints (X.quo U) (Y.quo V) (f.quoMap U V l) N r := by
  intro _ x y hx hy e
  obtain ⟨b,hb,t⟩ := Y.rep (f (X.view x hx))
  exact (h t).trans ((target.tint hb hy).mpr (calc
    _ = V.proj (Y.view b hb) := (V.proj_view b hb).symm
    _ = V.proj _ := congrArg _ t.symm
    _ = f.quoMap U V l _ := (f.quoMap_proj U V l _).symm
    _ = _ := (congrArg (f.quoMap U V l).apply (U.proj_view x hx)).trans e))

end Boat

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime} {x : ℝˢ}

variable {y w : ℝˢ} {j : ℕˢ}
variable {A : z.mat}

lemma sign_iy₂ (hp : z.Has p) (h : z.Pass x y A) :
    Paints (p := p) (z.stage₂ p x) (z.stage₂ p y) (z.vy₂ p x y A) z.sea (z.nib A) := by
  intro _ u v hu hv e
  have t := Obj.view_eq.mp ((z.vy₂_view hp h hu).symm.trans e)
  have t : z.H.act (z.track A) u = v := sub_eq_zero.mp (Zone.mem_bot.mp t)
  subst v
  exact z.color_track hp h (z.stage₂_num h.left.strip hu) (z.stage₂_num h.right.strip hv)

lemma sign_iy (hp : z.Has p) (h : z.Pass x y A) :
    Paints (p := p) (z.stageY p x) (z.stageY p y) (z.vy p x y A) z.tailstock (z.nib A) := by
  rw [z.vy_crop hp h]
  exact (((z.sign_iy₂ hp h).subMap ((z.vy₂ p x y A).carries_rollIm (z.B/2))).mono
    (show z.sea ≤ z.tailstock from le_sup_left)).quoMap
    (((z.vy₂ p x y A).onCrop (z.B/2)).carries_rollIm z.B)
    (z.master_fitsY hp h.right.strip)

end Boat
end OAI.NumberTheory.RankCircuits.Square

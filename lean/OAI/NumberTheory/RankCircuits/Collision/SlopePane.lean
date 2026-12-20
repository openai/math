/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.SlopeBar
public import OAI.NumberTheory.RankCircuits.Collision.Delay
public import OAI.NumberTheory.RankCircuits.Collision.Skylight

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Square Igneous Freeze VF ScaleSeq Por Assembly Window Stairs

variable [PlaceAPI]
variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)

namespace Session
variable {R} {r : Grove} (S : Session R r)

variable {w h : ℝˢ}
variable (W : Size w ε) (H : Size h ε)

abbrev paneCar := S.hot.chamber W H

lemma paneSilent (ok : (r.pane w h).OK z.main) :
    (Skylight.slope ok).Silent (S.paneCar W H) := by
  refine Slope.silent _ _ fun x p e => ?_
  have H' : Size (x*h) ε := by trop
  have l : x*h ≤ h := mul_le_of_le_one_left (by trop) p.2.le
  exact ⟨_,_,_,S.hot.trim W H W H' le_rfl l,(Skylight.ker ok p).symm,
    (S.hot.chamber_law W H').trans (S.hot.chamber_law W H).symm⟩

lemma paneDelay {i s} (hs : r.Tag ε i s) (fit : (r.pane w h).Fits z.main s)
    (u : r.tube z.main s h ⟶ₕ (r.pane w h).chamber z.main)
    (e : u.comp (r.into z.main s h) = (r.pane w h).shutter z.main s)
    {d} (l : Skylight.spill (r.pane w h) s + step z.main.G ≤ d)
    (m : z.main.G.Mod d) :
    (S.slopeBar hs H).flag.Via u ((Skylight.slope fit.ok).flag.shift d m) := by
  refine Slope.delay _ _ (Skylight.spill_bound fit).1 l m fun x y p q k => ?_
  rw [S.tailBar_image,e]
  exact Skylight.spillway fit p q k

end Session
end OAI.NumberTheory.RankCircuits.Collision

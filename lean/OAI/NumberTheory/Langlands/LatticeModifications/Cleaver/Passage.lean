module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Draught
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.DuoPass
import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Impression

/-! # Crossing of trips -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open Peak PIT Lab Wall Rees Kiosk Supply Filter

variable {r : Roster} {S : Wall.Shape r} {I : Type} {M : Machine I}
variable {w : Kiosk M} {x y : Pod S M} {v : Arena S M} {p : Duo x y v}

open Fissure Lane

variable (u : w.Ready p)
include u

private lemma slots
    (s : w.Seed) (a : x.edict.Packet) (b : y.edict.Packet)
    {z}
    (h : Swarm v.wharf.st z (w.lot x y s a b).box) :
    Crossing v.wharf.st z x.F.slots (w.wx x s a).box (w.wy y b).box false ∧
    Crossing v.wharf.st z y.F.slots (w.wy y b).box (w.wx x s a).box true := by
  have mx := wx_marked u s a
  have my := wy_marked u b
  have cx := mx.clean
  have cy := my.clean
  have rx := mx.regular.regular
  have ry := my.regular.regular
  have fx := mx.allowed.fits
  have fy := my.allowed.fits
  rw [← u.fits.left.uf] at cx rx fx
  rw [← u.fits.right.uf] at cy ry fy
  have reg : ∀ᶠ i in v.wharf.st.U.f, ((w.lot x y s a b).box.use i).Regular := by
    filter_upwards [rx,ry,cx.use_mul cy] with _ x y le
    intro _ t
    rcases Finset.mem_union.mp (le t) with g|g
    · exact x _ g
    · exact y _ g
  refine ⟨⟨h,reg,?_,cx,cy⟩,⟨h,reg,?_,cy,cx⟩⟩
  · filter_upwards [fx, fy] with _ x y
    exact ⟨x.1, fun _ t e => Finset.disjoint_left.mp u.slots e (y.1 _ t)⟩
  · filter_upwards [fx, fy] with _ x y
    exact ⟨y.1, fun _ t e => Finset.disjoint_left.mp u.slots (x.1 _ t) e⟩

theorem crossing
    {j : Peak.Side} {d : Rees.Deck (passive x y j)} {c}
    (a : TripLog w x y c j d)
    {z} (h : Swarm v.wharf.st z (packet a).box) :
    Crossing v.wharf.st z (active x y j).F.slots
      (bareSheet a).box (staticSlot a.s).box (rev j) := by
  cases j
  · exact (slots u _ _ _ h).1
  · exact (slots u _ _ _ h).2

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver

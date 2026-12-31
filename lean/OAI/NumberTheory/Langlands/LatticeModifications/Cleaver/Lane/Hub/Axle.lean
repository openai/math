module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Hub
import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Widen

/-! # Turning the active wheel -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open Peak PIT Lab Wall Rees Kiosk Cache.Freight Filter
open _root_.CategoryTheory DG

namespace Lane
variable {r : Roster} {S : Shape r} {I : Type} {M : Machine I}
variable {w : Kiosk M} {x y : Pod S M} {c : ℚ}
variable {j : Peak.Side} {d : Deck (passive x y j)}


namespace Hub
variable {H : Hedge M} {g : Gear d}
variable {R : Reader M (active x y j).P.Yaw} {A : Mint R.heart}
variable (h : Hub w x y c j H g R A)

include h in
theorem supports (a : Bay w x y c j d) :
    (active x y j).F.supports (lotGrain a).width := by
  obtain ⟨_,s⟩ := h.stock
  have p := (h.charge.grown a).width.supports
  have st : H.st = (active x y j).wharf.st := s.station
  rw [congrArg Station.F st] at p
  exact p

variable {h}
variable {a b : TripLog w x y c j d}

theorem step_live (e : h.Move a b) :
    (seat w x y j H R).roll.live (h.point b) (live a) := by
  obtain ⟨_,s⟩ := h.stock
  have k : (lotGrain a.s).width ≤ (lotGrain b.s).width :=
    le_of_tendsto_of_tendsto (h.charge.grown a.s).width.tendsto
      (h.charge.grown b.s).width.tendsto e.legal.width
  refine widen h.healthy s.basic (h.sunlit a) (q :=
    0 + (lotGrain b.s).width + (live a).val.tag.width)
    (add_le_add_left (add_le_add_right k _) _) ?_
  change (active x y j).F.supports (_ - (0 + (lotGrain a.s).width + _))
  rw [add_sub_add_right_eq_sub, add_sub_add_left_eq_sub]
  intro i hi
  simp [h.supports _ i hi]
variable [CastLaw]

theorem rides {P} (k : Passage.Admits P (active x y j).edict)
    (r : P.Reads R (active x y j).edict.st (active x y j).edict.head)
    (e : h.Move a b) {f} (v : (active x y j).edict.program.Go false
      (live a).val (live b).val f) :
    P.pass false (localSheet a) (localSheet b) (hops e f) := by
  obtain ⟨_,s⟩ := h.stock
  exact (read_zigzag (B := seat w x y j H R) s k r (along e) (p := live a) (q := live b)
    v (h.sunlit a) (step_live e) (h.sunlit b)).1

theorem dot_turn (e : h.Move a b) {g : live a ⟶ live b} {f}
    (v : Tokened g f) :
    Links (h.dot a) (h.dot b)
      (h.spoke.turn a b e g)
      (A.up.map (R.map (localSheet a) (localSheet b) (hops e f))) := by
  obtain ⟨_,s⟩ := h.stock
  obtain ⟨p,rfl⟩ := v
  exact Reel.chime (B := seat w x y j H R) s h.reel (along e) (p := live a) (q := live b)
    p (h.sunlit a) (step_live e) (h.sunlit b)

@[expose]
def Wheel.voucher {V} (q : h.Wheel V) : h.spoke.Voucher V where
  zero := q.zero
  iso a := h.dot a ≪≫ A.up.mapIso (q.coin a)
  travels a b u σ f k e t v m z :=
    ((dot_turn e t).trans ((q.square a b u σ f k e t v m z).map A.up)).eqn

end Hub
end Lane
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver

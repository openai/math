/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Ink
public import OAI.NumberTheory.RankCircuits.Collision.Dark
public import OAI.NumberTheory.RankCircuits.Collision.Unison

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Prism Pas

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}

lemma pass_rev (w : Bool) :
    Fits (zRot (baton w)) (pass w) (iid lane) := by
  intro i j e
  have h : j = pass w i := by simpa using pass_fits w i j e
  rw [h]
  unfold pass; standardize; simp

def toggle (b : Board lane V) (w : Bool) := b.rot (baton w)

namespace Venue
variable {b : Board lane V} (h : Venue g b) (w : Bool)
include h

lemma toggle_hom : (toggle b w).hom = b.seat (zRot (baton w)) :=
  h.seats.covers.rot_hom _

lemma toggle_sq : toggle b w * toggle b w = 1 := by
  apply Iso.hom_injective
  change (toggle b w).hom * (toggle b w).hom = 1
  have m := h.seats.covers.ok_rot (baton w)
  have e := zRot_mul_inv (baton w)
  rw [show (baton w)⁻¹ = baton w by unfold baton; standardize; rfl] at e
  rw [h.toggle_hom,← h.seats.covers.mul m m,e,h.seats.covers.one]



lemma plays {X} (p : Book g b X) :
    Unison (X (iid lane)) ((toggle b w).move (X (pass w))) := by
  have d : Dark g (X (iid lane)) ((toggle b w).move (X (pass w))) := by
    have twice (Y) : (toggle b w).move ((toggle b w).move Y) = Y := by
      change toggle b w • toggle b w • Y = Y; rw [← mul_smul,h.toggle_sq,one_smul]
    constructor
    · rw [Hears,Flag.leak_id,← (toggle b w).over_move,
          twice, ← Iso.leak_eq_over, h.toggle_hom]
      exact p.hears (zHt_rot _) (pass_fits w)
    · rw [Hears,Flag.leak_id, ← Iso.leak_eq_over,h.toggle_hom]
      exact p.hears (zHt_rot _) (pass_rev w)
  rtrop only [h.small,d.nd h.toRoom (p.fits _) ((p.fits _).map (toggle b w).cutMap)]

end Venue
end OAI.NumberTheory.RankCircuits.Collision

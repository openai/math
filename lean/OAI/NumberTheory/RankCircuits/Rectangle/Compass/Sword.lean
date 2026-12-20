/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Compass.True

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

/-- Tail via kernel toward notched slot. -/
def fishtail (s : Slot) (p : HPrime) (q : ℕˢ) :=
  (z.clipHull s (z.notch s q) p .sep).ker

include hp hs

lemma marks_fishtail (q) :
    Marks (z.hull s p .sep) (z.fishtail s p q)
      (z.stern (p := p) s .sep ⊔ z.ghost (z.notch s q)) := by
  have m := (z.plot_clipHull hp hs z.valid_sep (z.notch_le s q)).ker
  rwa [Rod.one_pull,stern,← z.berth_pad (z.notch_le s q),Wind.sup,z.ghost_wind] at m

lemma true_tail (q) :
    (z.trueGlass s p f l k).hom.image (z.fishtail s p q) = z.fishtail s p q :=
  z.fix_true f l k hp hs (z.marks_fishtail hp hs q) le_sup_left
    (((z.plot_trueGlass f l k hp hs).low.to le_sup_left).sup
      ((z.ghost_sends ..).to le_sup_right))

lemma raise_tail {r : z.Pen p} {g : (z.hull s p .sep).obj.End} (c : z.Cruise g r)
    {a b} (d : r.Sends (z.ghost (z.notch s a)) (z.ghost (z.notch s b))) :
    g.image (z.fishtail s p a) ≤ z.fishtail s p b :=
  c.paints.maps (z.marks_fishtail hp hs _) (z.marks_fishtail hp hs _) le_sup_left
    ((c.low.to le_sup_left).sup (d.to le_sup_right))

variable {f} (u : ∀ j, z.k.TensorUnit p (f j))
include u

lemma true_torque {A B h} (uh : z.HasOrder A B l k h) (q) :
    ((z.upright s p .sep .sep (z.fromInt A)).comp
      ((z.trueGlass s p f l k).hom.comp
      ((z.carry s p .sep .sep (z.atPrime p (z.spin f l k))).comp
      (z.upright s p .sep .sep (z.fromInt B))))).image (z.fishtail s p q)
        ≤ z.fishtail s p (q+h) := by
  have n := z.note_poem s (z.atPrime p (z.spin f l k))
  have c := z.cruise_note hp hs z.valid_sep z.valid_sep n
    (n.stable _ (z.whirl_ok l k u) (Or.inl le_rfl))
  exact z.raise_tail hp hs
    ((z.cruise_upright hp hs z.valid_sep (z.ok_fromInt A)).comp
      ((z.plot_trueGlass f l k hp hs).comp
        (c.comp (z.cruise_upright hp hs z.valid_sep (z.ok_fromInt B)))))
    (z.boost_ghost l k u uh s n q)

end Boat
end OAI.NumberTheory.RankCircuits.Square

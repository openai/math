/- Changed for OAI.NumberTheory.EllipticRank: replaced old Twin bridge with double-hull analog of Vessel.Carry -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Mail.Prepaid
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Curtain
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Lift

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX Params

namespace Boat
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {s t : Slot} {A B : z.localMat p} {r : z.Pen p}

/-- Like carry; now for the double hull. -/
def carry₂ (s p) (A : z.localMat p) :=
  z.sail₂ s s p (z.poem s A)

@[legal] theorem legal_carry₂ : Legal z.carry₂ := by unfold carry₂; legal

variable (hp : z.Has p) (hs : z.Live s)
include hp hs

lemma twin_note (n : z.Note s r A) (h : r.Sends (z.plain s) (z.plain s)) :
    z.Cruise₂ (z.carry₂ s p A) r := by
  have e := (z.note_poem s A).agree n
  refine (z.plot_sail₂ hp hs hs ?_).congr ((e _).to (z.ghost_for ..))
  intro c x m
  have := (((e _).to (z.ghost_le ..)) m).add (h m)
  rwa [Rod.sub_hit,sub_add_cancel] at this

lemma twin_visa (h : z.Visa s .canon .canon A) (n : z.Note s r A) :
    z.Cruise₂ (z.carry₂ s p A) r :=
  z.twin_note hp hs n (h.sends n)

lemma twin_poem (h : z.Visa s .canon .canon A) :
    z.Cruise₂ (z.carry₂ s p A) (z.poem s A) :=
  z.twin_visa hp hs h (z.note_poem s A)

lemma carry₂_one : z.carry₂ s p 1 = Hom.id _ :=
  (z.twin_note hp hs (z.note_one s) (Rod.sends_one.mpr le_rfl)).eq
    (z.model_hull₂ hp hs).idPlot rfl

lemma carry₂_add (h : z.Visa s .canon .canon A) (k : z.Visa s .canon .canon B) :
    z.carry₂ s p (A+B) = z.carry₂ s p A + z.carry₂ s p B :=
  (z.twin_visa hp hs (h.add k) ((z.note_poem s A).add (z.note_poem s B))).eq
    ((z.twin_poem hp hs h).add (z.twin_poem hp hs k)) rfl

lemma carry₂_mul (h : z.Visa s .canon .canon A) (k : z.Visa s .canon .canon B) :
    z.carry₂ s p (A*B) = (z.carry₂ s p A).comp (z.carry₂ s p B) :=
  (z.twin_visa hp hs (h.mul k) ((z.note_poem s A).mul (z.note_poem s B))).eq
    ((z.twin_poem hp hs h).comp (z.twin_poem hp hs k)) rfl

lemma clipHull_carry₂ (l : t ≤ s) (h : z.Visa s .canon .canon A) :
    (z.clipHull₂ s t p).comp (z.carry₂ s p A) =
      (z.carry₂ t p A).comp (z.clipHull₂ s t p) :=
  ((z.plot_clipHull₂ hp hs l).comp (z.twin_poem hp hs h)).eq
    ((z.twin_visa hp (hs.mono l) (h.mono l) ((z.note_poem s A).mono l)).comp
      (z.plot_clipHull₂ hp hs l)) (by simp)

lemma carry₂_mask (U) (f : IPred (z.k.fin p)) :
    (z.carry₂ s p (z.mask f)).image U ≤ U := by
  have h := z.twin_note hp hs (z.note_mask f s) (z.prune_sends ..)
  exact h.paints.prunes h.source U

lemma carry₂_ver {M} (ok : z.OK M) :
    z.carry₂ s p (z.vertical p M) = z.upright₂ s p M :=
  (z.twin_note hp hs (z.note_nib ..) (z.nib_berth ok ..)).eq
    (z.cruise_upright₂ hp hs ok) rfl

lemma carry_drain {q a b} (hq : z.Seat q) (ha : z.Valid a) (hb : z.Valid b)
    (h : z.Visa s .canon .canon A) (k : z.Visa s a b A) :
    Mounts (z.carry₂ s p A) (z.carry s p a b A) (z.drain s p q a) (z.drain s p q b) :=
  z.drain_mount hp hs hq ha hb hs (z.twin_poem hp hs h) (z.cruise_poem hp hs ha hb k)

end Boat
end OAI.NumberTheory.RankCircuits.Square

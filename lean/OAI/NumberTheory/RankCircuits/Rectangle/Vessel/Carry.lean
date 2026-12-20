/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Course
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Visa

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {s t : Slot} {A B : z.localMat p} {r q : z.Pen p}
variable {a b : Mode}

/-- Local matrix action. -/
def carry (s p a b) (A : z.localMat p) :=
  z.sail s s p a b (z.poem s A)

@[legal] theorem legal_carry : Legal z.carry := by unfold carry; legal
variable (hp : z.Has p) (hs : z.Live s)
variable (ha : z.Valid a) (hb : z.Valid b)

include hp hs ha hb

lemma cruise_note (n : z.Note s r A) (h : r.Sends (z.berth s a) (z.berth s b)) :
    z.Cruise (z.carry s p a b A) r := by
  have e := (z.note_poem s A).agree n
  refine (z.plot_sail hp hs hs ha hb ?_).congr ((e _).to (z.ghost_stern ..))
  intro c x m
  have := (((e _).to (z.ghost_le ..)) m).add (h m)
  rwa [Rod.sub_hit,sub_add_cancel] at this

lemma cruise_visa (h : z.Visa s a b A) (n : z.Note s r A) :
    z.Cruise (z.carry s p a b A) r := z.cruise_note hp hs ha hb n (h.sends n)

lemma cruise_poem (h : z.Visa s a b A) :
    z.Cruise (z.carry s p a b A) (z.poem s A) :=
  z.cruise_visa hp hs ha hb h (z.note_poem s A)

lemma cruise_one (h : z.Visa (p := p) s a b 1) :
    z.Cruise (z.carry s p a b 1) 1 :=
  z.cruise_visa hp hs ha hb h (z.note_one s)

omit hb in
lemma carry_one : z.carry s p a a 1 = Hom.id _ :=
  (z.cruise_one hp hs ha ha (z.visa_one le_rfl le_rfl)).eq (z.model_hull hp hs ha).idPlot rfl

lemma carry_add (h : z.Visa s a b A) (k : z.Visa s a b B) :
    z.carry s p a b (A+B) = z.carry s p a b A + z.carry s p a b B :=
  (z.cruise_visa hp hs ha hb (h.add k) ((z.note_poem s A).add (z.note_poem s B))).eq
    ((z.cruise_poem hp hs ha hb h).add (z.cruise_poem hp hs ha hb k)) rfl

lemma carry_mul {d} (hd : z.Valid d) (h : z.Visa s b d A) (k : z.Visa s a b B) :
    z.carry s p a d (A*B) = (z.carry s p b d A).comp (z.carry s p a b B) :=
  (z.cruise_visa hp hs ha hd (h.mul k) ((z.note_poem s A).mul (z.note_poem s B))).eq
    ((z.cruise_poem hp hs hb hd h).comp (z.cruise_poem hp hs ha hb k)) rfl

lemma clipHull_carry (l : t ≤ s) (h : z.Visa s a b A) :
    (z.clipHull s t p b).comp (z.carry s p a b A) =
      (z.carry t p a b A).comp (z.clipHull s t p a) :=
  ((z.plot_clipHull hp hs hb l).comp (z.cruise_poem hp hs ha hb h)).eq
    ((z.cruise_visa hp (hs.mono l) ha hb (h.mono l) ((z.note_poem s A).mono l)).comp
      (z.plot_clipHull hp hs ha l)) (by simp)

omit hp hs ha hb
variable {M : z.mat}

abbrev upright (s p a b) (M : z.mat) :=
  z.carry s p a b (z.vertical p M)

/-- Power action. -/
abbrev rowPower (s p a) (e : ℕˢ) := z.upright s p a a (z.powMat p e)

section
/-- Vertical action (double). -/
def upright₂ (s p) (M : z.mat) := z.sail₂ s s p (z.nib M)

@[legal] theorem legal_upright₂ : Legal z.upright₂ := by unfold upright₂; legal

lemma nib_berth (h : z.OK M) (s a) : (z.nib (p := p) M).Sends (z.berth s a) (z.berth s a) := by
  rw [← Rod.pull_iff]
  astd with h; exact fun c => a₀.nib_le M h c _

include hp hs

lemma cruise_upright₂ (h : z.OK M) : z.Cruise₂ (z.upright₂ s p M) (z.nib M) :=
  z.plot_sail₂ hp hs hs (z.nib_berth h ..)

end
include hp hs ha

lemma cruise_upright (h : z.OK M) : z.Cruise (z.upright s p a a M) (z.nib M) :=
  z.cruise_note hp hs ha ha (z.note_nib ..) (z.nib_berth h ..)

lemma cruise_power (e) : z.Cruise (z.rowPower s p a e) (z.ballast e).pen := by
  rw [← z.nib_p]
  refine z.cruise_note hp hs ha ha (z.note_nib ..) ?_
  rw [z.nib_p,← Rod.send_iff]
  exact z.ballast_le_nat ..

end Boat
end OAI.NumberTheory.RankCircuits.Square

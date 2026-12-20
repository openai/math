/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Arc
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Hold
public import OAI.NumberTheory.RankCircuits.Lens.Cell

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
variable {s t : Slot} {a b : Mode}

lemma bow_part (l : t ≤ s) (x) (K : z.soil p) :
    (z.bow s.a x - z.bow t.a x).Sends K (z.ghost t) := by
  intro c y _
  by_cases h : c.Lit t
  · rw [Rod.sub_hit,bow,bow]
    by_cases k : c ∈ z.fog s.a x
    · rw [z.prune_on k,z.prune_on ((h.fog l x).mp k),sub_self]; simp
    · rw [z.prune_off k,z.prune_off ((h.fog l x).not.mp k),sub_self]; simp
  · exact z.ghost_all h _

def rotor (s p a) (x : ℝˢ) : RadialView (z.hull s p a).obj :=
  fun y => z.sail s s p a a (z.bow x y)

/-- Radial projectors on slot by arc masks. -/
def radar (s p a) := z.rotor s p a s.a

@[legal] theorem legal_rotor : Legal z.rotor := by unfold rotor; legal
@[legal] theorem legal_radar : Legal z.radar := by unfold radar; legal
variable (hp : z.Has p) (hs : z.Live s)
variable (ha : z.Valid a) (hb : z.Valid b)

include hp hs ha

lemma cruise_rotor (x y) : z.Cruise (z.rotor s p a x y) (z.bow x y) :=
  z.plot_sail hp hs hs ha ha (z.bow_sends ..)

lemma cruise_radar (x) : z.Cruise (z.radar s p a x) (z.bow s.a x) := z.cruise_rotor hp hs ha ..

lemma rotor_rainbow :
    z.Rainbow (z.hull s p a) (z.stern (p := p) s a) (z.bowtop s a)
      (z.rotor s p a) (z.bar*s.t) s.a s.b where
  model := z.model_hull hp hs ha
  legal := by legal
  sign x y := (z.cruise_rotor hp hs ha x y).paints
  pos := s.a_pos
  le := s.lt.le
  cap := s.b_le.trans (by rw [mul_comm]; gcongr <;> trop)
  md := by trop
  density c hc := by
    rw [stern,bowtop,←stroke_four_two,Wind.swap,density_wind]
    exact z.density_gust hs (by trop) (z.beats_bar p) a c (Cell.fog_lit.mp hc)
  total := by
    rw [mul_assoc, ←s.full.muOn,s.muOn_full]
    exact (z.model_hull hp hs ha).size.trans (z.vol_stern hp hs a)

lemma radar_on : (z.radar s p a).On s.a s.b := (z.rotor_rainbow hp hs ha).on

lemma radar_rank {x y} (c : s.Cell x y) :
    ((z.radar s p a).slice x y).range.dim = z.B * (z.unit * z.G.res (s.muOn x y)) := by
  have k := z.rotor_rainbow hp hs ha
  rw [radar,k.slice c.1 c.2.1 c.2.2]
  have d := k.dim c.1 c.2.1 c.2.2
  rw [mul_assoc,←c.muOn] at d
  rw [mul_left_comm _ z.unit,mul_comm z.unit,← div_eq_iff z.unit_pos.ne']
  rw [z.payload (by trop)]; exact (Scale.res_eq d.symm).symm

lemma clipHull_radar (l : t ≤ s) (x) :
    (z.clipHull s t p a).comp (z.radar s p a x) =
      (z.radar t p a x).comp (z.clipHull s t p a) := by
  have h := z.plot_clipHull hp hs ha l
  refine (h.comp (z.cruise_radar hp hs ha x)).eq_of
    ((z.cruise_radar hp (hs.mono l) ha x).comp h) ?_
  rw [one_mul,mul_one]
  exact (z.bow_part l x _).to (z.ghost_stern ..)

include hb

lemma radar_carry {A : z.localMat p} (h : z.Visa s a b A) (x) :
    (z.radar s p b x).comp (z.carry s p a b A) =
      (z.carry s p a b A).comp (z.radar s p a x) :=
  let k := z.cruise_poem hp hs ha hb h
  ((z.cruise_radar hp hs hb x).comp k).eq (k.comp (z.cruise_radar hp hs ha x)) (z.bow_comm ..)

end Boat
end OAI.NumberTheory.RankCircuits.Square

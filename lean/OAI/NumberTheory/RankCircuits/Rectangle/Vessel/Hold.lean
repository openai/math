/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Carry
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Bisect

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
variable (hp : z.Has p) (hs : z.Live s)

include hp hs

lemma vol_stern (a) :
    z.vol (z.stern (p := p) s a) (z.bowtop s a) =ₐ[z.G.v] z.bar * s.mu := by
  rw [stern,bowtop, ← stroke_four_two, Wind.swap, Wind.vol]
  exact z.vol_gust hp hs (by trop) (z.beats_bar p) a

omit hp hs in
lemma payload {w} (h : z.G.Mod w) : z.B * z.G.res w = z.G.res (z.bar * w) :=
  (Scale.res_mul (by trop) h).symm

lemma free_hull₂ :
    (z.hull₂ s p).obj.Free (2*z.B) (z.unit * z.G.res s.mu) :=
  (z.model_hull₂ hp hs).free_eight rfl (by
    have e := (z.model_hull₂ hp hs).size.trans
      (z.vol_gust hp hs (by trop) (z.beats_full p) _)
    rw [mul_left_comm _ z.unit,mul_comm z.unit,← div_eq_iff z.unit_pos.ne']
    rw [show 2*z.B = z.G.res (2*z.bar) by rtrop,←Scale.res_mul (by trop) (by trop)]
    exact (Scale.res_eq e.symm).symm)

lemma free_hull (a) :
    (z.hull s p a).obj.Free z.B (z.unit * z.G.res s.mu) :=
  (z.model_hull_any hp hs a).free_four (z.stroke_four_two _) (by
    rw [mul_left_comm _ z.unit,mul_comm z.unit,← div_eq_iff z.unit_pos.ne']
    rw [z.payload (by trop)]
    rtrop [(z.model_hull_any hp hs a).size.trans (z.vol_stern hp hs _)])

variable (ha : z.Valid a) (hb : z.Valid b)

include ha hb

lemma stern_top : z.stern (p := p) s a ≤ z.bowtop s b :=
  z.stroke_inward hp hs (by trop) (by trop) (by norm_num)

lemma carry_one_range (h : z.Visa (p := p) s a b 1) :
    Marks (z.hull s p b) (z.carry s p a b 1).range (z.bowtop (p := p) s a) := by
  have := (z.cruise_one hp hs ha hb h).range
    (z.model_hull hp hs ha) (z.model_hull hp hs hb)
  rwa [Rod.one_send, sup_of_le_right (z.stern_top hp hs hb ha)] at this

lemma carry_dim (h : z.Visa (p := p) s a b 1) :
    (z.carry s p a b 1).range.dim / z.unit =
      z.B * z.G.res s.mu - (z.wharf s p b - z.wharf s p a) := by
  have lo := z.stern_top hp hs hb ha
  have hi : z.bowtop (p := p) s a ≤ z.bowtop s b := Wind.mono _ h.le
  have m := z.model_hull hp hs hb
  have d := z.vol_stern hp hs b
  have l : z.vol (z.bowtop (p := p) s a) (z.bowtop s b) = z.drag s p b - z.drag s p a := by
    rw [← z.debt_eq hi,drag_sub,bowtop,bowtop,debt_wind]
  rw [← z.vol_add m.link lo hi,l] at d
  rw [z.payload (by trop)]
  rtrop [m.dim (z.carry_one_range hp hs ha hb h) lo hi,z.wharf_follows hp hs ha,z.wharf_follows hp hs hb]

end Boat
end OAI.NumberTheory.RankCircuits.Square

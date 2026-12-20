/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Sight
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Spark

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {z} {s t : Slot} {k : ℕˢ}

namespace Hinge
variable (h : z.Hinge s t p k)
include h

lemma fourth_slits :
    z.stroke 4 ◃ z.plain (p := p) s ≤ z.slit s t ∧
    z.stroke 4 ◃ z.plain (p := p) t ≤ z.slit t s := by
  have l : (1 : ℕˢ) ≤ 4 := by norm_num
  exact ⟨(z.stroke_anti l _).trans h.stroke_slits.1,(z.stroke_anti l _).trans h.stroke_slits.2⟩

lemma ker_Hi_above {e : ℕˢ} (l : (s.t + t.t / p.num^k) * p.log ≤ₐ[z.G.v] z.fare p e) :
    (z.rowPower t p .canon e).range ≤ (z.sightHi s t p).ker := by
  obtain ⟨g,c,a⟩ := h.slit_high_above
  exact (z.rowPower_anti h.has h.high z.valid_canon
    (e := g) (by trop)).trans
      ((z.marks_power h.has h.high z.valid_canon g).le h.marks_Hi
        (Wind.mono _ (sup_le h.fourth_slits.2 a)))

lemma ker_Hi_below {e : ℕˢ} (l : z.fare p e ≤ₐ[z.G.v] (s.t - t.t / p.num^k) * p.log) :
    (z.sightHi s t p).ker ≤ (z.rowPower t p .canon e).range := by
  obtain ⟨g,c,a⟩ := h.slit_high_below
  exact (h.marks_Hi.le (z.marks_power h.has h.high z.valid_canon g)
    (Wind.mono _ (a.trans le_sup_right))).trans
      (z.rowPower_anti h.has h.high z.valid_canon (by trop))

lemma ker_Lo_above :
    (z.hull s p .canon).obj.rollIm (z.G.res ((t.t+s.t)*p.log/t.a)) ≤
      (z.sightLo s t p).ker := by
  have hs := h.low; have ht := h.high; have hp := h.has
  obtain ⟨d,u,r⟩ := z.pulse_high (p := p) ht (by trop) (by trop)
    (show z.ask p s + z.ask p t ≤ₐ[z.G.v] ((t.t+s.t)*p.log/t.a)*t.a by
      rw [div_mul_cancel₀ _ t.a_pos.ne',add_mul]
      trop [z.ask_approx hp s,z.ask_approx hp t])
  exact (z.marks_hull_roll hp hs z.valid_canon u).le h.marks_Lo
    (Wind.mono _ (sup_le h.fourth_slits.1 (h.slits_u r).1))

lemma ker_Lo_below :
    (z.sightLo s t p).ker ≤
      (z.hull s p .canon).obj.rollIm (z.G.res ((t.t-s.t)*p.log/t.b)) := by
  have hs := h.low; have ht := h.high; have hp := h.has
  rcases le_or_gt (z.G.res ((t.t-s.t)*p.log/t.b)) 0 with neg|pos
  · rw [rollIm_nonpos' _ neg]; exact le_top
  obtain ⟨d,u,r⟩ := z.pulse_low (p := p) ht (by trop) pos
    (x := z.ask p t - z.ask p s) (by
      rw [div_mul_cancel₀ _ t.b_pos.ne',sub_mul]
      trop [z.ask_approx hp s,z.ask_approx hp t])
  exact h.marks_Lo.le (z.marks_hull_roll hp hs z.valid_canon u)
    (Wind.mono _ ((h.slit_u r).trans le_sup_right))

lemma ker_Lo_layer {w : Slot} (l : w ≤ s) (e : w.I = s.I) :
    (z.sightLo s t p).ker ⊓ (z.clipHull s w p .canon).ker ≤
      (z.hull s p .canon).obj.rollIm (z.G.res ((t.t - (s.t-w.t))*p.log/t.b)) := by
  have hs := h.low; have ht := h.high; have hp := h.has; have hw := hs.mono l
  rcases le_or_gt (z.G.res ((t.t - (s.t-w.t))*p.log/t.b)) 0 with neg|pos
  · rw [rollIm_nonpos' _ neg]; exact le_top
  obtain ⟨d,u,r⟩ := z.pulse_low (p := p) ht (by trop) pos
    (x := z.ask p t + z.ask p w - z.ask p s) (by
      rw [div_mul_cancel₀ _ t.b_pos.ne',sub_mul,sub_mul]
      trop [z.ask_approx hp s,z.ask_approx hp t,z.ask_approx hp w])
  refine (h.marks_Lo.inf (z.plot_clipHull hp hs z.valid_canon l).ker).le
    (z.marks_hull_roll hp hs z.valid_canon u) ?_
  rw [Rod.one_pull,stern,← z.stroke_two_four,wake,← Wind.inf,Wind.le_iff,
    ← z.berth_pad l .canon,Wind.sup,z.ghost_wind,
    inf_comm,sup_inf_assoc_of_le _ h.fourth_slits.1,inf_comm]
  exact sup_le_sup le_rfl (h.slit_layer l e r)
end Hinge

end Boat
end OAI.NumberTheory.RankCircuits.Square

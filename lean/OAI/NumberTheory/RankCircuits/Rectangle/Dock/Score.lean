/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Keel

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

namespace Cell
variable {z} (c : z.Cell p)

/-- p has this many ticks at this slot. -/
@[internal] def tempo (s : Slot) : ℤˢ := ★(c.P.e (c.room s).j)

/-- From ticks to price. -/
@[internal] def score (s : Slot) (x : ℤˢ) :=
  (x : ℝˢ) * c.tick / c.freq / z.n * c.pitch s

lemma score_le (s) (x y) : c.score s x ≤ c.score s y ↔ x ≤ y := by
  rw [score,score,mul_le_mul_iff_left₀ (by trop),div_le_div_iff_of_pos_right (by trop),
    div_le_div_iff_of_pos_right (by trop),mul_le_mul_iff_left₀ (by trop)]
  standardize; exact_mod_cast Iff.rfl

lemma score_add (s x y) : c.score s (x+y) = c.score s x + c.score s y := by
  simp [score,hintCast_add,add_mul,add_div]

lemma score_nat (s) (d : ℕˢ) : c.score s d = c.height d * c.pitch s := by
  rw [score,hintCast_hnatCast,height]

lemma score_tempo (s) (e) : c.score s (c.tempo s * e) = z.fare p e := by
  astd; push_cast
  rw [mul_right_comm,c.P.e_mul,zpow_neg,Atlas.Chip.freq,rho]
  have h := rho_pos p (c.room s).j
  rw [rho] at h
  field_simp [c.cell.pos'.ne']

end Cell


section
omit [PrismAPI]

@[internal] def ask (p : HPrime) (s : Slot) := z.fare p (s.m z.n)

@[trop_trigger ask] lemma ask_nonneg (s) (p) : 0 ≤ z.ask p s := z.fare_nonneg ..

@[trop_trigger ask] lemma ask_approx (hp : z.Has p) (s) :
    z.ask p s =ₐ[z.G.v] s.t * p.log := by
  rw [ask,z.fare_eq,load,hintCast_hnatCast]
  exact (z.runs_slot s).mul_right (by trop)

end

lemma Cell.Lit.score_m {z : Params} {c : z.Cell p} {s} (h : c.Lit s) :
    c.score s (c.tempo s * c.panes s) = z.ask p s := by
  rw [Cell.score_tempo,h.panes,ask]

end Params
end OAI.NumberTheory.RankCircuits.Square

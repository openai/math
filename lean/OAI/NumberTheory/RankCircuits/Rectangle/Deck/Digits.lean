/- Changed for OAI.NumberTheory.EllipticRank: geometric layer -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Box
public import OAI.NumberTheory.EllipticRank.Ambient.Basin.Basin

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

namespace Params
variable (z : Params) {p : HPrime} {x y : ℝˢ} {j k : ℕˢ}

/-- j digits give the width x. -/
structure Digits (p) (j : ℕˢ) (x) : Prop where
  hp : z.Has p
  strip : z.Strip x
  approx : z.fare p j =ₐ[z.G.v] x

lemma step_digits (hp : z.Has p) (hx : z.Strip x) : z.Digits p (z.step p x) x :=
  ⟨hp,hx,z.step_approx hp hx.1⟩

lemma fare_nat_le : z.fare p j ≤ z.fare p k ↔ j ≤ k := by
  rw [z.fare_mono]; standardize; exact_mod_cast Iff.rfl

variable {z}
namespace Digits
variable (h : z.Digits p j x)

include h
lemma bound : j ≤ z.countMaster p := by
  rw [← z.fare_nat_le (p := p)]
  apply le_trans _ (z.fare_step ..).1
  have v := h.strip
  -- Need gap 1.
  have small : z.fare p j ≤ x + 1 := by trop [h.approx]
  exact small.trans (by trop)

lemma runs : z.runs j =ₐ[z.G.v] x / p.log := by
  have a : z.runs j = z.fare p j / p.log := by
    have n := z.n_pos; have g := p.log_pos
    standardize with n g; push_cast; field_simp
  rw [a,div_eq_mul_inv,div_eq_mul_inv]
  exact h.approx.mul_right (by trop [h.hp])

lemma min (hy : z.Digits p k y) (l : x ≤ₐ[z.G.v] y) :
    z.Digits p (min j k) x := by
  rcases le_total j k with a|a
  · rwa [min_eq_left a]
  rw [min_eq_right a]
  refine ⟨h.hp,h.strip, ?_⟩
  have := (z.fare_nat_le (p := p)).mpr a
  trop [h.approx,hy.approx]

lemma max (hy : z.Digits p k y) (l : y ≤ₐ[z.G.v] x) :
    z.Digits p (max j k) x := by
  rcases le_total k j with a|a
  · rwa [max_eq_left a]
  rw [max_eq_right a]
  refine ⟨h.hp,h.strip, ?_⟩
  have := (z.fare_nat_le (p := p)).mpr a
  trop [h.approx,hy.approx]

end Digits

variable [PrismAPI] (z)

lemma wall_density (j r) (c : z.Cell p) :
    z.density (z.wall j r) z.earth c = z.runs j * c.height (z.rhythm r c) := by
  astd
  rw [Atlas.len]
  simp only [lane_reduce,zpow_natCast]
  rw [← crate,length_crate]
  have hd : (Module.finrank ℚ fld.K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  field_simp

lemma wall_vol (h : z.Digits p j x) :
    z.vol (z.wall (p := p) j 8) z.earth =ₐ[z.G.v] (2*z.bar) * x := by
  rw [show (2*z.bar) * x = p.log * (x / p.log * (2*z.bar)) by
    have := p.log_pos.ne'; field_simp]
  have hp := h.hp; have hx := h.strip
  refine z.vol_constant hp (by trop) (fun c => ?_)
  rw [wall_density]
  exact h.runs.mul (z.beats_full p c) (by trop [h.runs]) (by trop [z.beats_full p c])

end Params
end OAI.NumberTheory.RankCircuits.Square

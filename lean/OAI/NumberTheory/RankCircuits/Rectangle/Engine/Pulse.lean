/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Land
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Measure
public import OAI.NumberTheory.RankCircuits.Rectangle.Fare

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

@[internal] def lo := ★(c.cell.a)
@[internal] def freq := ★(c.cell.b)
@[internal] def tick := ★(c.P.μ)
@[internal] def height (d : ℕˢ) : ℝˢ := d * c.tick / c.freq / z.n

@[trop_trigger freq] lemma frequencies :
    1 ≤ c.lo ∧ c.lo ≤ c.freq ∧ c.freq = (1+z.dust p) * c.lo := by
  astd
  exact ⟨a₀.g.cell_a _,c.cell.lt.le,by simpa [Mesh.err] using a₀.g.cell_step c.i⟩

@[trop_trigger tick] lemma tick_bounds :
    0 < c.tick ∧ c.tick ≤ (z.n:ℝˢ)⁻¹ := by
  have le : c.tick ≤ hexp (-z.n) := by astd; exact a₀.tiny _
  exact ⟨by standardize; exact c.P.μ_pos, le.trans (z.dust_fine p).2.2⟩

@[trop_trigger height] lemma height_nonneg (d) : 0 ≤ c.height d :=
  div_nonneg (div_nonneg (mul_nonneg (by trop) (by trop)) (by trop)) (by trop)

lemma height_mono {d e} : c.height d ≤ c.height e ↔ d ≤ e := by
  rw [height,height, div_le_div_iff_of_pos_right (by trop),
    div_le_div_iff_of_pos_right (by trop), mul_le_mul_iff_left₀ (by trop)]
  standardize; exact_mod_cast Iff.rfl


lemma height_add (d e) : c.height (d+e) = c.height d + c.height e := by
  standardize; push_cast; ring

end Cell

abbrev Pulse (p : HPrime) := z.chip p ⟶ᵢ ℕˢ

/-- d has the indicated height (as an exponent for u). -/
def Beats (d : z.Pulse p) (h : ℝˢ) : Prop :=
  ∀ c : z.Cell p, c.height (d c) =ₐ[z.G.v] h

@[internal] def pulse (p) (h : ℝˢ) : z.Pulse p :=
  ★[a := z.atlas p,n := z.n](fun c => a.g.depth c.P (h*n) c.i)

lemma pulse_le {c : z.Cell p} {h d} : z.pulse p h c ≤ d ↔ h ≤ c.height d := by
  rw [Cell.height, le_div_iff₀ (by trop), le_div_iff₀ (by trop), mul_comm (h*_)]
  standardize
  exact ceilDepth_le

lemma pulse_est {h} (hh : 0 ≤ h) (c : z.Cell p) :
    h ≤ c.height (z.pulse p h c) ∧
    c.height (z.pulse p h c) ≤ h + c.tick / c.freq / z.n := by
  refine ⟨z.pulse_le.mp le_rfl,?_⟩
  rw [Cell.height, div_le_iff₀ (by trop), div_le_iff₀ (by trop),
    add_mul, div_mul_cancel₀ _ (by trop), add_mul, div_mul_cancel₀ _ (by trop), mul_comm (h*_)]
  standardize with hh
  exact ceilDepth_over (mul_nonneg c.cell.pos'.le (by positivity))

lemma beats_pulse {h} (hh : 0 ≤ h) (p) : z.Beats (z.pulse p h) h := by
  intro c; trop [z.pulse_est hh c]


/-- multiple of beat (1/4 bar) -/
@[internal] def rhythm (r : ℕˢ) : z.Pulse p := ★(fun c => r * c.beat)

lemma beats_rhythm (r : ℕˢ) (hr : z.G.Mod (r : ℝˢ)) :
    z.Beats (p := p) (z.rhythm r) (r * (z.bar/4)) := by
  intro c
  rw [show c.height (z.rhythm r c) =
      r * c.height (z.pulse p (z.bar/4) c) by
    standardize; push_cast; unfold Atlas.Chip.beat; ring]
  have := z.beats_pulse (h := z.bar/4) (by trop) p c
  trop +ring [(r : ℝˢ) * (c.height (z.pulse p (z.bar/4) c) - z.bar/4)]

lemma beats_full (p) : z.Beats (p := p) (z.rhythm 8) (2*z.bar) := by
  convert z.beats_rhythm (p := p) 8 (by norm_num; trop) using 1
  norm_num; ring

lemma beats_bar (p) : z.Beats (p := p) (z.rhythm 4) z.bar := by
  convert z.beats_rhythm (p := p) 4 (by norm_num; trop) using 1
  norm_num; ring

lemma beats_film (p) : z.Beats (p := p) (z.rhythm 2) (z.bar/2) := by
  convert z.beats_rhythm (p := p) 2 (by norm_num; trop) using 1
  norm_num; ring


@[internal, trop_unfold] def wideMaster := z.bar^2
@[internal] def countMaster (p) := z.step p z.wideMaster

@[internal] def runs (k : ℕˢ) : ℝˢ := k / (z.n : ℝˢ)

omit [PrismAPI]
lemma runs_step (p) {x} (hx : 0 ≤ x) :
    x / p.log ≤ z.runs (z.step p x) ∧ z.runs (z.step p x) ≤ x/p.log + 1/z.n := by
  have h := z.fare_step p x
  rw [max_eq_left hx,z.fare_eq,load] at h
  simp only [hintCast_hnatCast] at h
  rw [div_le_iff₀ p.log_pos, ← mul_le_mul_iff_left₀ p.log_pos
    (b := z.runs (z.step p x)), add_mul, div_mul_cancel₀ _ p.log_pos.ne',
    one_div, ← div_eq_inv_mul]
  exact h

@[trop_trigger runs] lemma run_master (p) :
    0 ≤ z.runs (z.countMaster p) ∧
    z.runs (z.countMaster p) =ₐ[z.G.v] z.wideMaster / p.log := by
  unfold countMaster
  trop [z.runs_step p (x := z.wideMaster) (by trop)]

end Params
end OAI.NumberTheory.RankCircuits.Square

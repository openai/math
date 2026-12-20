/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Digits
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Tight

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
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime} {x : ℝˢ}

/-- Double section as `Stage`. -/
@[reducible] def stage₂ (p : HPrime) (x : ℝˢ) : z.Stage :=
  ⟨z.red₂ p (z.v x),⊥,bot_le⟩

@[reducible] def stageFilm (p : HPrime) (x : ℝˢ) : z.Stage :=
  (z.stage₂ p x).sub (z.film x p)

/-- Middle section as `Stage`. -/
@[reducible] def stageY (p : HPrime) (x : ℝˢ) : z.Stage :=
  (z.stageFilm p x).quo ((z.film x p).obj.rollIm z.B)

@[legal] theorem legal_stage₂ : Legal z.stage₂ := by unfold stage₂; legal
@[legal] theorem legal_stageFilm : Legal z.stageFilm := by unfold stageFilm; legal
@[legal] theorem legal_stageY : Legal z.stageY := by unfold stageY; legal

lemma stage₂_num (hx : z.Strip x) : (z.stage₂ p x).num ≤ z.master p := by
  exact z.under hx

variable {j : ℕˢ}

lemma fits_stage₂ (hp : z.Has p) (hx : z.Strip x)
    (hi : j ≤ z.countMaster p) (fare : x ≤ₐ[z.G.v] z.fare p j) :
    Fits (z.stage₂ p x) (z.wall (p := p) j 8) z.earth where
  hp := hp
  low := z.sea_wall hi le_rfl
  le := z.wall_earth ..
  cover := le_sup_right
  num := by rw [z.hot_earth hp]; exact z.stage₂_num hx
  den := by
    rw [wall_8]; exact z.clears hp hx hi fare

lemma model_stage₂ (h : z.Digits p j x) :
    Model (z.stage₂ p x) (z.wall (p := p) j 8) z.earth := by
  have hx := h.strip
  apply (z.fits_stage₂ h.hp hx h.bound (by trop [h.approx])).model
  change _ ≤ₐ[_] (((z.red₂ p (z.v x)).dim - (⊥ : z.H.Zone z.w).dim) / z.unit).val
  rw [Chassis.red₂,z.Q.dim_red_pos h.hp, z.dim_strip hx,
    Zone.dim_bot,sub_zero,show 2*z.B = z.G.res (2*z.bar) by rtrop,
    mul_left_comm _ z.unit, mul_div_cancel_left₀ _ z.unit_pos.ne',
    ← Scale.res_mul (by trop) (by trop)]
  rtrop [z.wall_vol h]

lemma master_fits₂ (hp : z.Has p) (hx : z.Strip x) :
    Fits (z.stage₂ p x) (z.wall (p := p) (z.countMaster p) 8) z.earth :=
  z.fits_stage₂ hp hx le_rfl (by unfold countMaster; trop [z.fare_step p z.wideMaster])

end Boat
end OAI.NumberTheory.RankCircuits.Square

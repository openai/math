module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Board
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ResourceBounds

/-!
# Sample board sizes
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Board

open Filter Topology OAI.NumberTheory.Transcendence.Schanuel Presentation

variable {ι : Type} {w : Board ι} {k S R H θ : ℝ}
variable {l : Filter ι} [l.NeBot] {t : ι → ℝ}

lemma Fits.large (h : w.Fits k S R H θ l t) :
    (w.P : ℝ) ≤ 2 * H * k / (θ * S) :=
  h.exists.choose_spec.large

omit [l.NeBot]

lemma Fits.tendsto (h : w.Fits k S R H θ l t)
    (hS : 0 < S) (hR : 0 < R) (hH : 0 < H)
    (ht : Tendsto t l (𝓝[>] (0 : ℝ))) :
    Tendsto w.N l atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  refine tendsto_atTop_mono' l ?_ ((tendsto_inv_nhdsGT_zero.comp ht).const_mul_atTop
    (by positivity : 0 < H * R / S))
  filter_upwards [h] with i hi
  rw [N, Nat.cast_mul]
  refine (le_of_eq ?_).trans hi.lowerN
  dsimp; ring

lemma Fits.t_mul_le (h : w.Fits k S R H θ l t)
    (ht : ∀ᶠ i in l, 0 < t i) :
    ∀ᶠ i in l, t i * (w.N i : ℝ) ≤ 2*H*R/S := by
  filter_upwards [h,ht] with i hi ti
  rw [← le_div_iff₀' ti, N, Nat.cast_mul]
  exact hi.upperN.trans_eq (by ring)

lemma Fits.polyn {b : ChargeScale ι} (h : w.Fits k S R H θ b.U b.t)
    {D : ℝ} (hd : 0 ≤ D) (ht : ∀ᶠ i in b.U, b.step i ≤ D * b.t i) :
    b.Polyn w.N := by
  apply ChargeScale.Polyn.of_pow (k := 1) (C := D * (2*H*R/S))
  filter_upwards [h.t_mul_le (.of_forall b.t_pos), ht] with i hi ti
  rw [pow_one, ← div_eq_mul_inv, le_div_iff₀' (b.step_pos i)]
  exact (mul_le_mul_of_nonneg_right ti (by positivity))
    |>.trans (by rw [mul_assoc]; gcongr)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Board

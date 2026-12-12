module

public import OAI.NumberTheory.Transcendence.Schanuel.WeightCut.Shift
public import OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Twists

/-!
# Scales and widths for specialization

The selected indices give a growth scale and a specialization scale. At fixed measurement
radius, the width of the interval of weights satisfies the logarithmic bound required for path
transport.
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization

open Calibration MovingFlags Filter

variable {p : Plan}

abbrev ramp (f : SelectedScales p) : LogScale f.V where
  height i := p.K (f.n i)
  grows := f.K_grows

abbrev special (f : SelectedScales p) (w : Waist p) : LogScale f.V where
  height i := w.S (f.n i)
  grows := w.S_grows.comp f.tendsto

abbrev band (p : Plan) (R n : ℕ) := WeightCut.band R (p.K n)

lemma fitsBand (p : Plan) (R : ℕ) : PathTransport.BandFits p (band p R) := by
  obtain ⟨c, hc⟩ := exists_gt (2 * (R : ℝ))
  refine ⟨c / Real.log 2, ?_⟩
  filter_upwards [((WeightCut.band_tendsto R).comp p.K_grows).eventually
    (ge_mem_nhds hc)] with n hn
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (Real.log_pos one_lt_two)).mpr
    ((div_le_iff₀ (p.log_K_pos n)).mp hn)

end OAI.NumberTheory.Transcendence.Schanuel.Specialization

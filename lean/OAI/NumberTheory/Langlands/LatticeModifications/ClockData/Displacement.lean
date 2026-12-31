module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockDefs
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
# Comparing volume-onset ratios
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter Topology

variable {Leg : Type} {c : ClockData Leg}

variable [Fintype Leg]

namespace ClockData

variable (c)

/-- Density from onset speeds alone. -/
def onsetProd (t : c.Color) : ℝ :=
  ∏ i, c.speed t i ^ c.dim i

lemma onsetProd_pos (t) : 0 < c.onsetProd t :=
  Finset.prod_pos fun _ _ => pow_pos (c.speed_pos ..) _

lemma continuous_onsetProd : Continuous c.onsetProd :=
  continuous_finsetProd _ fun i _ => ((continuous_apply i).comp c.continuous_speed).pow _

@[simp] lemma onsetProd_zero : c.onsetProd 0 = 1 := by
  simp [onsetProd, speed, len]

lemma onsetProd_shift (t) (r) :
    c.onsetProd (c.shift r t) = c.onsetProd t / c.vol r := by
  simp only [onsetProd, speed_shift, div_pow, Finset.prod_div_distrib, ← c.vol_prod_panel r]

lemma onsetProd_sub (t u) : c.onsetProd (t - u) = c.onsetProd t / c.onsetProd u := by
  simp only [onsetProd, speed, len, Pi.sub_apply, Real.exp_sub, inv_div', div_pow,
    Finset.prod_div_distrib]

end ClockData
end OAI.NumberTheory.Langlands.LatticeModifications

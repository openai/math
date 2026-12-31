module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.ProfileRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.RawGeometry
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Marginal
import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Below
import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.FarExact
import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Calibrate

/-! Geometry-only calibration rules: the exact far slice formula
implies its asymptotic version for continuous profiles. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ground

open Filter Topology Pattern
open scoped ENNReal

variable {G : Ground} [G.Places] [G.OrbitRules] [G.LambdaRules] [G.Shrinking] [G.Marginal]

private theorem exact_profile {b : Pattern G.Z} (h : b.IsProfile) (a : G.Z) :
    ∀ᶠ f in Far.escape G,
      G.D b (a / f.jump) 1 f.pt / ENNReal.ofReal (f.duration a) = ENNReal.ofReal (b a) := by
  filter_upwards [eventually_far_exact (s := {a}) isCompact_singleton h] with f k
  rw [k a rfl, mul_comm, ENNReal.mul_div_cancel_right
    (ENNReal.ofReal_pos.mpr (f.duration_pos a)).ne' ENNReal.ofReal_ne_top]

variable (G) [CylRules G.K]

theorem calibrationRules : G.CalibrationRules where
  calibrate _ := calibrate G
  far {F} h a := by
    rw [tendsto_order]
    constructor
    · intro r hr
      obtain ⟨b, k, lim⟩ := canBlend_cyl.exists_below_seq h isOpen_univ
      obtain ⟨n, hn⟩ := ((ENNReal.tendsto_ofReal (lim a trivial)).eventually
        (lt_mem_nhds hr)).exists
      obtain ⟨c, q, m, -⟩ := k n
      filter_upwards [exact_profile ⟨c, q⟩ a] with f e
      rw [← e] at hn
      exact hn.trans_le (ENNReal.div_le_div_right (D_mono m.le.2 _ _ _) _)
    · intro r hr
      obtain ⟨b, k, p⟩ := F.exists_tightens_profile
      obtain ⟨n, hn⟩ := ((ENNReal.tendsto_ofReal (k.tendsto a)).eventually (gt_mem_nhds hr)).exists
      filter_upwards [exact_profile (p n) a] with f e
      rw [← e] at hn
      exact (ENNReal.div_le_div_right (D_mono (k.envelope n).le.2 _ _ _) _).trans_lt hn

end OAI.NumberTheory.Langlands.FundamentalCurve.Ground

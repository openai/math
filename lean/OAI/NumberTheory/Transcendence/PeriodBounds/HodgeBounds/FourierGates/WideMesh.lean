module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Wide
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.CircleBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.BoardOps

/-!
# Width verification

Compare ScheduleProof for cheap count, CaliperProof for limit arguments.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open Filter Topology OAI.NumberTheory.Transcendence.Schanuel Presentation Batch Winding Window

variable {ι : Type} {F : Pod ι} {w : Board ι} {k S R H θ : ℝ}

lemma calibrate [InterpolationSystem] (c : Pitch F) [Mask.Full c.m] (hR : 0 < R)
    (hw : w.Fits k S R H θ F.b.U F.b.t) :
    Cheap F.W.toPace w.all ∧
      ∃ μ, Tendsto (fun i => F.b.t i * w.m i / R) F.b.U (𝓝 μ) ∧
        Tendsto (fun i => F.b.t i * (w.m i - (1:ℝ)) / R) F.b.U (𝓝 μ) ∧
        θ/k ≤ μ ∧ μ ≤ 2*θ/k ∧ H/S ≤ w.P * μ := by
  constructor
  · obtain ⟨q,g⟩ := Mask.Full.lower (S := c.m)
    have p := hw.polyn (abs_nonneg q) (.of_forall fun i =>
      (g i).trans (mul_le_mul_of_nonneg_right (le_abs_self q) (F.b.t_pos i).le))
    have p' : F.b.Polyn (fun i => Fintype.card (w.all i)) := by
      simpa only [show ∀ i, Fintype.card (w.all i) = w.N i from fun i => Fintype.card_fin _] using p
    exact p'.mild_log (.of_forall fun i => Fintype.card_pos)
  · have n : ∀ᶠ i in F.b.U, F.b.t i * w.m i / R ∈ Set.Icc (θ/k) (2*θ/k) := by
      filter_upwards [hw] with i hi
      have t := F.b.t_pos i
      constructor
      · rw [le_div_iff₀ hR, ← div_le_iff₀' t]
        exact Eq.trans_le (by ring) hi.lower
      · rw [div_le_iff₀ hR, ← le_div_iff₀' t]; exact hi.upper.trans_eq (by ring)
    obtain ⟨μ,b,t⟩ :=
      isCompact_Icc.ultrafilter_le_nhds' (F.b.U.map fun i => F.b.t i * w.m i / R) n
    change Tendsto _ _ _ at t
    refine ⟨μ,t,?_,b.1,b.2,?_⟩
    · simpa [mul_sub,sub_div] using t.sub (F.b.t_zero.div_const R)
    · apply ge_of_tendsto (t.const_mul _)
      filter_upwards [hw] with i hi
      rw [← mul_div_assoc, mul_left_comm, le_div_iff₀ hR, ← div_le_iff₀' (F.b.t_pos i)]
      exact Eq.trans_le (by ring) hi.lowerN

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

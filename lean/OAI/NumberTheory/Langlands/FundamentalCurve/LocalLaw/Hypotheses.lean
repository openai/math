module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Base
public import OAI.NumberTheory.Langlands.CompactBasic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Input hypotheses on the stabilizer and contact measure

The asymptotic is `fc:contact:eq8`; in the real case we also need
`fc:localu:eq9` from projection to the Artin level for ℚ(i).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open _root_.MeasureTheory Set Filter Topology

variable (D : Type) [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]

/-- The contact asymptotic in the direction of positive time. -/
def FarLaw : Prop :=
  ∀ f : D → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun a => ∫ u, f (a⁻¹ * u) ∂lam) (comap time atTop) (𝓝 (∫ u, f u ∂vol))

structure FiniteHyp : Prop where
  compactLie : IsCompactLie (kerTime D)
  central : ∃ a : D, a ∈ Subgroup.center D ∧ 0 < time a
  period_pos : 0 < period D
  range_time : range (time : D → ℝ) = (AddSubgroup.zmultiples (period D) : Set ℝ)
  volume : vol {a : D | time a = 0} = ENNReal.ofReal (period D)
  farLaw : FarLaw D

structure RealHyp : Prop where
  reversal (f : D → ℝ) : TestOn {1}ᶜ f →
    ∫ u, scale u⁻¹ * f u⁻¹ ∂lam = ∫ u, f u ∂lam
  compactLie : IsCompactLie (kerTime D)
  central : ∃ c : ℝ → D, Continuous c ∧ (∀ t u, c (t + u) = c t * c u) ∧
    (∀ t, time (c t) = t) ∧ (∀ t, c t ∈ Subgroup.center D)
  period_eq : period D = 0
  volume : vol.map (time : D → ℝ) = volume
  farLaw : FarLaw D
  plus : ∃ H : Subgroup D, IsOpen (H : Set D) ∧
    ((lam.restrict (H : Set D)).map time).restrict (Ioi 0) =
      (MeasureTheory.volume.restrict (Ioi 0)).withDensity
        (fun t => ENNReal.ofReal (1 / (2 * (1 - Real.exp (-t)))))

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.Prices

/-!
# Rescaling (*Arithmetic estimates*, H9)

All the price rules apply in raw units (with support-scaled
sampling). The conversion factor may be arbitrary positive.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Concentration

open PeriodBounds ExactCosts MeasureTheory
open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

def PortionScale : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {B : ConicProfile K}
    {t : ℝ} (_ht : 0 < t) (p : Portion B t), p.PF →
    ∀ u : ℝ, 0 < u → ∃ q : Portion B u, q.PF

def DilationBounds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (P : Prices K)
    (t : ℝ → ℝ) (ht : ∀ u, 0 < u → 0 < t u),
    ∃ Q : Prices K, Q.bench = P.bench ∧
      ∀ (u : ℝ) (hu : 0 < u),
        let p := P.portion (t u) (ht u hu)
        let q := Q.portion u hu
        have hg : 0 < u / t u := div_pos hu (ht u hu)
        have hu' : u = u / t u * t u := (div_mul_cancel₀ _ (ht u hu).ne').symm
        (∀ σ, q.law σ = (p.law σ).map (fun x => x.dilate hg hu')) ∧
        (∀ (c : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue K) (hc : FinitePlace c),
          letI := c
          (q.finite c hc).law = (p.finite c hc).law.map (fun x => x.dilate hg hu'))

end OAI.NumberTheory.Transcendence.VolumeComparison.Concentration

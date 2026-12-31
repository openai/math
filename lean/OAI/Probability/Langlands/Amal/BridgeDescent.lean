module

public import OAI.Probability.Langlands.Amal.Bridge
public import OAI.Probability.Langlands.Amal.Sections
public import OAI.NumberTheory.Langlands.CouplingAttainment
public import OAI.Probability.Langlands.GridSpectrum

/-!
# Bridge obstruction

Under section descent a threshold grid represented by a bridge
cannot detect changes of row.
-/

@[expose] public section
namespace OAI.Probability.Langlands.Amal

open NumberTheory.Langlands

open _root_.MeasureTheory GridSpectrum

/-- Probability of a finite list of threshold events. -/
noncomputable def probAll (μ : Measure (Square ℝ)) (t : ℝ) (l : List (ℕ × ℕ)) : ℝ :=
  μ.real {s | ∀ p ∈ l, t ≤ s p.1 p.2}

class BridgeDescentAPI : Prop where
  obstruction {A B : Ac.{0}}
    [Tensor A] [Abel A] [Measured A] [TensorMeasured A] [LengthComplete A]
    [Tensor B] [Abel B] [Measured B] [TensorMeasured B] [LengthComplete B]
    (ha : BatterySequences A)
    (j : TFun A B) (hj : j.toAF.Scales 1) (hd : SectionDescent j)
    (μ : Measure (Square ℝ)) [IsProbabilityMeasure μ] (t : ℝ)
    (he : Exchangeable μ) (hdiss : Dissociated μ) (hs : Stable μ)
    (b : Bridge j (probAll μ t)) :
    μ {s | threshold t s 0 0 ≠ threshold t s 1 0} = 0

end OAI.Probability.Langlands.Amal


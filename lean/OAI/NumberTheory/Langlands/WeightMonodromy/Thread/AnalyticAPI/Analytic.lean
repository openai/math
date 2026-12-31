module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.Calibrated
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.SensorBasic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SensorRaw
public import OAI.NumberTheory.Langlands.Preserves
public import OAI.NumberTheory.Langlands.JensenTest.AC

/-!
# Joint Jensen tests for analytic sensors

Local input to the Jensen action used for Witt probes. In the setting of
a calibrated thermal and an analytic Jensen test, jointly all raw sensor
families with static windows and analytic, jointly fresh readings
(i.e. fresh as a tuple in each individual sensor) are good generators.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Rack Bose

class AnalyticAPI : Prop where
  sensors {K : Type} [NormedField K] {T : Thermal K}
    {Ω : Type} [TopologicalSpace Ω] {J : JensenTest Ω} {R : Subalgebra K (Ω → K)}
    (c : T.Calibrated) (ac : J.AC R) (M : Model T) :
    ∃ g, Sound J M.sys g ∧
      ∀ {ι : Type} [Fintype ι] (L : Lab finiteKit)
        {q : ℕ} {y : Ω → T.Tag → ι → L → K}
        (_hy : ∀ s, T.Fresh q (y s))
        (_hol : ∀ t j l, (fun s => y s t j l) ∈ R)
        (B : Body) {f : ι → ℂ → ℝ} (_hf : ∀ j, ∃ a, Band a (q*a) (f j)),
        (fun s => (T.sensor L B f (y s)).pt M) ∈ g _

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread

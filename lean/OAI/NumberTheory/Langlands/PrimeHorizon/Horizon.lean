module

public import OAI.NumberTheory.Langlands.Prime
public import OAI.NumberTheory.Langlands.TimeGroup.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Vague limit for primes. -/

@[expose] public noncomputable section

open Filter Topology MeasureTheory

namespace OAI.NumberTheory.Langlands

/-- Vague limit for primes, tested against class functions.

Concretely, see Paper 2 (fc:orb:degree-one); here stated also at full level.
One can pick **any** lift in the Frobenius set at each prime. Averaging
class functions automatically handles conjugation. The set of primes
can drop finitely many and can include or omit any primes of higher degree. -/
class PrimeHorizon (K : Type) [Group K] [TopologicalSpace K]
    [GalCompact K] [Stabilizers K] [MeasurableSpace K] [BorelSpace K] : Prop where
  tendsto {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
    {S : Set (FinPlace F)} (hS : S ∈ degreeOne F)
    (z : FinPlace F → ZF K ι) (hz : ∀ v ∈ S, z v ∈ frobs K ι v)
    (f : ZF K ι → ℂ) (hf : Continuous f) (hc : HasCompactSupport f)
    (hclass : ∀ x y, f (x * y * x⁻¹) = f y) :
    Tendsto (fun t : ℝ =>
      ∑' v : S, (Real.log (v.1.q) / v.1.q) •
        f ((Multiplicative.ofAdd (-t), 1) * z v))
      atTop (𝓝 (∫ x, f x ∂TimeGroup.kappa (KF K ι)))

end OAI.NumberTheory.Langlands

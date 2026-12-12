module

public import OAI.NumberTheory.Transcendence.Drive.Defs
public import OAI.NumberTheory.Transcendence.MixedTate.LoopD.Rep
public import OAI.NumberTheory.Transcendence.MixedTate.LoopD.Lower

/-! # Drive rigidity: outputs for the orbit and measure arguments -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LoopD

open Drive MixedTate.Kalman

/-- Qualitative regime: for fixed degree test and prime, the rigidity test
holds (at all large scales and then all large height budgets). -/
def DRigid : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
    (ι : Type) [DecidableEq ι] [Fintype ι] (V : Vertex K ι),
    V.Ready False → Continuous V.gal →
    ∀ (d : ℕ) (p : Nat.Primes),
      ∀ᶠ s in Filter.atTop, ∀ᶠ B in Filter.atTop,
        Rigid s p K (rho d V.P) ((rho d).comp (V.galMod (level s p))) B

/-- Lower bounds at all large height budgets. If `Q`, the regime is
quantitative: there is no initial height threshold. The scale threshold
is polynomial in degree. -/
def DAmp : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
    (ι : Type) [DecidableEq ι] [Fintype ι] (V : Vertex K ι)
    (Q : Prop), V.Ready Q → Continuous V.gal →
    ∃ c : ℕ, ∀ d s : ℕ, (d+2)^c ≤ s →
      ∃ B₀ : ℝ, 1 ≤ B₀ ∧ (Q → B₀ = 1) ∧
      ∀ B ≥ B₀, ∀ (L : IntermediateField ℚ ℂ) [NumberField L],
        K ≤ L → Lower s L (rho d V.P) B

end OAI.NumberTheory.Transcendence.LoopD

module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.SpreadGeneration
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Tests
public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries

/-!
# Graph flags

*Arithmetic estimates* §8 Lemma 8.9 and context (L19596–613).
`liberal` as in `Slot.GenL`. We take sums at the generic point
in standard coordinates. Thus graph flags need exactly two coordinates;
changing the presentation of the unit or the sum (in these same
coordinates) doesn't matter.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

open Matrix
open scoped PowerSeries LaurentSeries

open Filter
open scoped _root_.Topology

variable {K : IntermediateField ℚ ℂ}

/-- A graph set as in Lemma 8.9. -/
structure GraphSet (liberal : Bool) (S : Set K⟦X⟧) : Prop extends Rich S where
  gen (a) (ha : a ∈ S) :
    ∃ (U : Slot 2 K Unit) (V : Slot 2 K PairIx),
      U.IsUnit ∧ U.IsSum U V ∧ V.GenL liberal (ModuleFlag.graph a)

/-- Records the series of a logarithmic integral normalized to vanish
at the center of the arc. Here `r` times 2πi is the central logarithm;
the integral is for the exponential path of log `L(s)+r·2πi`
minus `r` times the positive loop. -/
def IsLogPeriod (ζ : K) (r : ℚ) (f : K⟦X⟧) : Prop :=
  ∃ (y : Polynomial K) (L : ℂ → ℂ), y.eval 0 = ζ ∧
    AnalyticAt ℂ L 0 ∧ L 0 = 0 ∧
    taylorSeries 0 L = PowerSeries.map (algebraMap K ℂ) f ∧
    ∀ᶠ s in 𝓝 (0 : ℂ),
      let t := y.eval₂ (algebraMap K ℂ) s
      t ≠ 0 ∧ t ≠ 1 ∧ Complex.exp (L s + r * (2 * Real.pi * Complex.I)) = t

def FromLogRatios (S : Set K⟦X⟧) : Prop :=
  ∃ (ζ : K) (r : ℚ) (d : K⟦X⟧), d ≠ 0 ∧ IsLogPeriod ζ r d ∧
    ∀ a ∈ S, IsLogPeriod ζ r (a * d)

/-- The graph lemma, including density and the choice by log ratios.
Plus the remark on scalar multiplication vs morphisms in the category. -/
class Graphs : Prop where
  shift (liberal : Bool) {K : IntermediateField ℚ ℂ} [IsAlgClosed K]
      {n : Type} [DecidableEq n] [Fintype n] (X : Slot 2 K n) (F) (i : ℤ) :
    X.GenL liberal F → X.GenL liberal (F.shift i)
  supply (liberal : Bool) (K : IntermediateField ℚ ℂ) [IsAlgClosed K]
      (h : Algebra.trdeg ℚ K < Cardinal.aleph0) :
    ∃ S : Set K⟦X⟧, GraphSet liberal S ∧ FromLogRatios S
  available (liberal : Bool) {K : IntermediateField ℚ ℂ} [IsAlgClosed K]
      (U : Slot 2 K Unit) (V : Slot 2 K PairIx) (S : Set K⟦X⟧) :
    U.IsUnit → U.IsSum U V → GraphSet liberal S →
      ∀ a ∈ S, V.GenL liberal (ModuleFlag.graph a)
  is_graph {K : IntermediateField ℚ ℂ} (a : K⟦X⟧) :
    (∀ v : PairIx → K⸨X⸩, v ∈ ModuleFlag.graph a 1 ↔ v (.inr ()) = (↑a : K⸨X⸩) * v (.inl ())) ∧
    (∀ v : PairIx → K⟦X⟧,
      v ∈ (ModuleFlag.graph a).integral 1 ↔ v (.inr ()) = a * v (.inl ()))
  dense {K : IntermediateField ℚ ℂ} (S : Set K⟦X⟧) :
    Rich S → ∀ (a : K⟦X⟧) (j : ℕ), ∃ b ∈ Subring.closure S, PowerSeries.X ^ j ∣ a - b
  not_morphism {K : IntermediateField ℚ ℂ} [IsAlgClosed K]
      (U : Slot 2 K Unit) (S : Set K⟦X⟧) :
    U.IsUnit → Rich S →
      ∃ a ∈ S, (¬ U.Map U (PowerSeries.constantCoeff a • (1 : Matrix Unit Unit K))) ∧
        (¬ ∃ M, U.Map U M ∧ castA M = a • (1 : Matrix Unit Unit K⟦X⟧))

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

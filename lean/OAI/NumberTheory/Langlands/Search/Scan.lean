module

public import OAI.NumberTheory.Langlands.Search.Window
public import OAI.NumberTheory.Langlands.Search.GaussBasic

/-!
# Scan probability and mass scale

The exact finite Gaussian scan probability is used for normalization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Search
open MeasureTheory

/-- Leading exponential tail factor at the reference threshold. -/
def tailBase (g n : ℕ) : ℝ := Real.exp (-((T g n : ℝ) ^ 2) / 2)

/-- Joint centered Gaussian with the stationary overlap covariance. -/
structure IsScanLaw (g n : ℕ) (μ : Measure (Win g n → ℝ)) : Prop where
  joint : Joint μ (fun i x => x i)
  cov (i j) : (∫ x, x i * x j ∂μ) = overlap g n i j

/-- The Gaussian scan law. -/
def scanLaw (g n : ℕ) : Measure (Win g n → ℝ) :=
  Classical.epsilon (IsScanLaw g n)

/-- Probability of a threshold crossing in one scan. -/
def pScan (g n : ℕ) (z : ℝ) : ℝ :=
  (scanLaw g n).real {x | ∃ i, target g n z ≤ x i}

/-- Mass unit for the asymptotic search. -/
def Cfg.mass {g n : ℕ} (p : Cfg g n) : ℝ := pScan g n 0 * ∏ a, p.K a

end OAI.NumberTheory.Langlands.Search

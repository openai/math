module

public import OAI.NumberTheory.Langlands.Law.Purity
public import OAI.NumberTheory.Langlands.NeutralSeed
public import OAI.NumberTheory.Langlands.Serre.AbelClosure

import OAI.NumberTheory.Langlands.NeutralSeed.SeedClosure
import OAI.NumberTheory.Langlands.Law.ComparisonClosure

public section
namespace OAI.NumberTheory.Langlands.Law

variable {A C : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  [QLinear A] [AllLengths A]

/-- P4 neutral:pure. -/
theorem pure_split {c : ℝ} (hc : 0 < c) {d₀} (s : NeutralSeed A c d₀)
    {M D N : AF C A}
    (i : AT N D) (p : AT D M)
    (he : ∀ x, ShortExactA (i.app x) (p.app x))
    (ha : ∀ t, own D t = own N t + own M t) :
    StableSection p := by
  exact (ontoTests_of_add he ha).stable (s.hasSeed hc)

end OAI.NumberTheory.Langlands.Law

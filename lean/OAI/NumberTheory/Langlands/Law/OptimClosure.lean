module

public import OAI.NumberTheory.Langlands.Law.Result
public import OAI.NumberTheory.Langlands.NeutralSeed
public import OAI.NumberTheory.Langlands.Serre.AbelClosure

import OAI.NumberTheory.Langlands.NeutralSeed.SeedClosure
import OAI.NumberTheory.Langlands.Law.TreeClosure
import OAI.NumberTheory.Langlands.Law.Optim.ClassicClosure

/-! # P4 neutral:unifier -/

namespace OAI.NumberTheory.Langlands.Law

/-- Stable PP unification, including new coefficients. -/
public theorem unification {C A : Ac.{0}} [Tensor A] [Abel A]
    [Measured A] [TensorMeasured A] [QLinear A] [AllLengths A]
    {c : ℝ} (hc : 0 < c) {d₀} (s : NeutralSeed A c d₀) (M N : AF C A) :
    Unifies M N := by
  exact unifies (s.hasSeed hc) M N

end OAI.NumberTheory.Langlands.Law

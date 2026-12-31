module

public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.PolyHeight
public import OAI.NumberTheory.Langlands.SampleSet

/-!
# First-trace pole detection (statement)
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open _root_.Filter Asymptotics

/-- Pole detection, SampleSet version over ℚ. Strengthening conclusion as
algebraicity no longer assumed. -/
def Pole : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (X : FRep (QpBar p) (AbsGal ℚ)),
    X.IsContinuous → X.FinitelyRamified → X.Semisimple → PolyHeight X.char →
    ∀ S u, SampleSet S u →
    ∀ m : FinPlace ℚ → ℕ,
    (∀ v ∈ S, 0 < m v ∧ IsIntegral ℤ (m v * X.aFrobTrace v)) →
    ((fun v => Real.log (m v)) =o[cofinite ⊓ 𝓟 S] (fun v => Real.log v.q)) →
    ∀ v, X.UnramifiedAt v → ∀ x ∈ X.aFrobRoots v, IsIntegral ℤ x

end OAI.NumberTheory.Langlands.WeightMonodromy.LT

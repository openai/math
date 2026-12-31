module

public import OAI.NumberTheory.Langlands.FRep.TraceDefs
public import OAI.NumberTheory.Langlands.SplitGeneric

/-!
# Generic divisibility

Dichotomy for whether the first trace is divisible by the rational prime.
We only target this consequence of Theorem gn:thm:polar, which suffices
for label recovery.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open _root_.Filter

class GenericAPI : Prop where
  polar {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
      {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ} :
    X.TraceOK → X.IntegralBound ι E β →
    (∀ᶠ q in splitGeneric, ∀ v : FinPlace F, v.p = q →
      IsIntegral ℤ (X.aFrobTrace v / q.val)) ∨
    (∀ᶠ q in splitGeneric, ∀ v : FinPlace F, v.p = q →
      ¬ IsIntegral ℤ (X.aFrobTrace v / q.val))

end OAI.NumberTheory.Langlands.WeightMonodromy

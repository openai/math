module

public import OAI.NumberTheory.Langlands.AwayWeightsPurity
public import OAI.NumberTheory.Langlands.ComparisonAPI

/-!
# AW: exact compatibility
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open FRep

/-- AW:thm:local (ii); combine with `AwayBlockTheorem` for (i).
All possible members agreeing with the reference (including the reference itself)
inherit the arithmetic bound. At each place we have an algebraic model for all
eligible members, Galois-invariant up to isomorphism. Also separately on each weight. -/
def AwayPairTheorem [LocalWDData] : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (a : TraceMember F)
    (E : IntermediateField ℚ (AlgClosure ℚ)) (β : ℝ),
    a.X.ArithmeticBound a.ι E β →
    a.Agrees a ∧
    (∀ b, a.Agrees b → b.X.ArithmeticBound b.ι E β) ∧
    ∀ v : FinPlace F,
      (∃ M : WD (AlgClosure ℚ) (LocalWeil v.Comp), M.Rational E ∧
        ∀ b, a.Agrees b → v.p.val ≠ b.p → (M.map b.ι).Iso (b.X.wd v)) ∧
      ∀ w : ℕ, ∃ M : WD (AlgClosure ℚ) (LocalWeil v.Comp), M.Rational E ∧
        ∀ b, a.Agrees b → v.p.val ≠ b.p → (M.map b.ι).Iso ((b.X.weightBlock w).wd v)

end OAI.NumberTheory.Langlands.WeightMonodromy

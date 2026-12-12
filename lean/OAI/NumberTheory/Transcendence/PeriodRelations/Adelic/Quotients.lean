module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Basic

/-!
# A quotient of a pack

This condition allows not only taking tensor summands cut out by projectors,
but also changing de Rham frames over the parameter line.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic

open Polynomial Matrix

/-- Q is a quotient of P on some endpoint open. A surjection
over the de Rham base which pointwise (all conjugates) corresponds
to a rational Betti surjection. -/
def Pack.QuotientOf {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    (Q : Pack n) (P : Pack m) : Prop :=
  ∃ (D : qbar[X]) (_ : D.eval 1 ≠ 0) (F : Matrix n m (Localization.Away D)),
    ∀ b : Localization.Away D →+* ℂ,
      let σ := b.comp (algebraMap qbar _)
      let z := b (algebraMap qbar[X] _ X)
      ∃ R : Matrix n m ℚ, Function.Surjective R.mulVec ∧
        F.map b * (P σ z).val = (Q σ z).val * R.map (algebraMap ℚ ℂ)

def QuotientClosed (V : PackPred) : Prop :=
  ∀ ⦃n m : Type⦄ [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    ⦃Q : Pack n⦄ ⦃P : Pack m⦄, Q.QuotientOf P → V P → V Q

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic

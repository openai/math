module

public import OAI.NumberTheory.Langlands.WeightMonodromy.PrimeResults
public import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.FinishLaw

/-!
Dyadic and cumulative prime laws over ℚ.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Frequency

open PNT

/-- Z:dyadic and cumulative (including arbitrary finite omissions),
following the thm:D approach. -/
def DyadicOverQ [PeriodRings] : Prop :=
  ∀ {p : ℕ} [Fact p.Prime]
    (X : FRep (QpBar p) (AbsGal ℚ))
    (ι : QpBar p ≃+* ℂ) (w : ℤ) (S : Finset (FinPlace ℚ)),
  ForPartial X w S →
  Dyadic (ideals ℚ) (partialTrace X ι w S) (X.tateMult w) ∧
  Law (ideals ℚ) (partialTrace X ι w S) (X.tateMult w)

end OAI.NumberTheory.Langlands.WeightMonodromy.Frequency

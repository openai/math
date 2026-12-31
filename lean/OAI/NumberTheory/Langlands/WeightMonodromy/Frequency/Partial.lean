module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.FinishStatement

/-!
# Dyadic theorem and partial L-function continuation

Manuscript estimates, extended to the common number field context (Paper 7).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Frequency

open PNT

variable
  {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  (X : FRep (QpBar p) (AbsGal F))
  (ι : QpBar p ≃+* ℂ) (w : ℤ) (S : Finset (FinPlace F))

/-- Meromorphic continuation, zero-free except possible pole of
exactly the given order; in the shifted coordinate. -/
def HalfPlane : Prop :=
  ∃ G : ℂ → ℂ,
    (∀ z, 1/2 < z.re → AnalyticAt ℂ G z ∧ G z ≠ 0) ∧
    ∀ z, 1 < z.re →
      Summable (fun v => ‖partialFactor X ι S (z + w/2) v - 1‖) ∧
      HasProd (fun v => partialFactor X ι S (z + w/2) v) (G z / (z-1)^(X.tateMult w))

def NumberFieldConclusion [PeriodRings] : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (X : FRep (QpBar p) (AbsGal F))
    (ι : QpBar p ≃+* ℂ) (w : ℤ) (S : Finset (FinPlace F)),
  ForPartial X w S →
    Dyadic (ideals F) (partialTrace X ι w S) (X.tateMult w) ∧
    Law (ideals F) (partialTrace X ι w S) (X.tateMult w) ∧
    HalfPlane X ι w S

end OAI.NumberTheory.Langlands.WeightMonodromy.Frequency

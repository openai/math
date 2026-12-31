module

public import OAI.NumberTheory.Langlands.WeightMonodromy.PrimeResults
public import OAI.NumberTheory.Langlands.PNT.PNTEuler

/-!
# Sufficient analytic input from normalized Euler data
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.NormalLaw

open PNT

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

/-- Unnormalized arithmetic Euler product data (at good places). -/
structure Presents (D : EulerData F) (X : FRep (QpBar p) (AbsGal F))
    (ι : QpBar p ≃+* ℂ) (w : ℤ) : Prop where
  roots {v} : X.Good v → D.roots v = (X.aFrobRoots v).map ι
  admissible : Admissible (D.translate (w / 2)) (X.tateMult w)
  onLine : OnLine (D.translate (w / 2))

def Presentations [PeriodRings] : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (X : FRep (QpBar p) (AbsGal F))
    (ι : QpBar p ≃+* ℂ) (w : ℤ),
    X.Geometric → X.Semisimple → X.HasWeight ι (-w) →
    ∃ D, Presents D X ι w

end OAI.NumberTheory.Langlands.WeightMonodromy.NormalLaw

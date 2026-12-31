module

public import OAI.NumberTheory.Langlands.FRep.Recognized

/-!
# The attainment (recurrence) step

A positive extremal exponent over the rationals is reached
at some conjugate of a Frobenius root for every good prime.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

set_option autoImplicit false

open _root_.Filter

variable {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal ℚ)} {ι : AlgClosure ℚ →+* QpBar p}
    {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}

/-- Minimal exponent; take `E` finite normal. -/
structure Extremal (X : FRep (QpBar p) (AbsGal ℚ)) (ι : AlgClosure ℚ →+* QpBar p)
    (E : IntermediateField ℚ (AlgClosure ℚ)) (β : ℝ) : Prop extends X.TraceOK, X.Recognized ι E β where
  normal : Normal ℚ E
  least {t : ℝ} (ht : X.Recognized ι E t) : β ≤ t

def Hits (X : FRep (QpBar p) (AbsGal ℚ)) (ι : AlgClosure ℚ →+* QpBar p) (β : ℝ)
    (v : FinPlace ℚ) : Prop :=
  ∃ a, ι a ∈ X.aFrobRoots v ∧ ∃ σ : AlgClosure ℚ →+* ℂ, ‖σ a‖ = (v.q : ℝ) ^ β

def Attainment : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal ℚ)} {ι E β},
    Extremal X ι E β → 0 < β → ∀ v, X.BigGood v → Hits X ι β v

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

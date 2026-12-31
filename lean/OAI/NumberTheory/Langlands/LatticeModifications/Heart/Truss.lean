module

public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Step
public import OAI.NumberTheory.Langlands.ULPlan.Total

/-! # Flat-step splitting interface -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Heart

open scoped Ac
variable [Serre.Available.{0}]
  {I J : Type} {S : I → Type}
  (U : UFrame I) (V : ∀ i, UFrame (S i)) (W : UFrame J)
  (H : J → Heart) (p : ∀ i, S i → J)

/-- Sampling from a flat step to a nested step.
At any admissible flat family we get an identification with the
corresponding rows, compatible with all family arrows.
The rows use the total-step wrapper (fallback for inadmissible families)
so a few bad rows are fine. -/
structure Truss where
  E : AF (step W H).C (step U (fun i => step (V i) (H ∘ p i))).C
  scales : E.Scales 1
  clasp (x) (hx : (plan W H).ok x) :
    Clasp (H := fun i => step (V i) (H ∘ p i)) E ((plan W H).totalObj x)
      (fun i => (plan (V i) (H ∘ p i)).totalObj (fun k => x (p i k)))
  rel (x y hx hy) (f : ∀ j, Mor (x j) (y j)) : (clasp x hx).Rel (clasp y hy)
    ((plan W H).totalMap x y f)
    (fun i => (plan (V i) (H ∘ p i)).totalMap (fun k => x (p i k))
      (fun k => y (p i k)) (fun k => f (p i k)))

end OAI.NumberTheory.Langlands.LatticeModifications.Heart

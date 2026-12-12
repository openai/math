module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.GraphEvaluation
public import Mathlib.Analysis.Meromorphic.Order

/-!
# Moved-center meromorphic transport input (§C12)

For strength and simplicity, formulated directly upstairs. We do not
need monodromy.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Metric Filter
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type}

/-- An effective divisor away from the closed disks. -/
def Away (P : ι → Port S) (D : S → ℕ) : Prop :=
  (Function.support D).Finite ∧ ∀ i, Disjoint (P i).disk (Function.support D)

def AtWorst (f : S → ℂ) (x : S) (n : ℕ) : Prop :=
  ∀ (t : Tile S), ∀ z ∈ t.source, t z = x →
    MeromorphicAt (f ∘ t) z ∧
    ((-(n : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (f ∘ t) z

/--
MovingCenters a meromorphic realization of T. Ports indexed by the left (input)
and right (output) fibers. U,V are change from local to upstairs frame.
Mode k (0-based) at input means exponent k−l; at output exponent k.
-/
def MovingCenters (P : ι ⊕ ι → Port S) (D : S → ℕ) (δ η : ℂ)
    {ρ : Type} [Fintype ρ] (U V : ι → Matrix ρ ρ ℂ)
    {m l : ℕ} (T : Matrix (ρ × Fin m) (ρ × Fin l) ℂ) : Prop :=
  ∀ (r a : ρ) (k : Fin l), ∃ f : S → ℂ,
    (∀ x, (∀ i, x ≠ place (P (.inl i)) δ) → AtWorst f x (D x)) ∧
    (∀ i, ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ),
        f (place (P (.inl i)) (δ + z)) = U i r a * z ^ ((k.val : ℤ) - l) + g z) ∧
    ∀ i, let h := fun z => f (place (P (.inr i)) (η + z))
         AnalyticAt ℂ h 0 ∧ ∀ j : Fin m,
           PowerSeries.coeff j.val (taylorSeries 0 h) = ∑ b, V i r b * T (b,j) (a,k)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

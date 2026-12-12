module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Projective.Defs

/-!
# The projective product property (adelic Subspace Theorem)

The target property for Adelic (paper 2), given any collection of coefficient
fields. Similar to Sharp (paper 6), but here even at finite places the
coefficients are allowed to be transcendental.

We use a field at each base place (`none`: infinity, `some p`: finite).
No restriction to real coefficients even at a real place.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic

open Arith CurvePeriods

abbrev Fields := ∀ b : Option Nat.Primes, IntermediateField ℚ (closureAt b)

/-- Auxiliary property: algebraic coefficients are available, and the
fields are stable under local conjugation. -/
structure AdmissibleFields (H : Fields) : Prop where
  alg (b) : algebraicClosure ℚ _ ≤ H b
  stable (b) (σ : closureAt b ≃+* closureAt b) (h : ∀ x, ‖σ x‖ = ‖x‖) :
    ∀ x ∈ H b, σ x ∈ H b

variable {K : Type} [Field K] [NumberField K] {d : Type} [Fintype d]

/-- Conclusion on small-product solutions, as `CurvePeriods.ProductConclusion`
but with a nonstrict (≤) threshold. Here `projHt` is *log* height. -/
def ProductBound (S : Marks K) (m : S → (d → K) → d → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ U : Finset (Submodule K (d → K)), (∀ W ∈ U, W ≠ ⊤) ∧
      ∀ x : d → K, x ≠ 0 →
        normalizedProduct m x ≤ Real.exp (-(Fintype.card d + ε) * projHt x) →
        ∃ W ∈ U, x ∈ W

def AdelicAt (S : Marks K) (H : Fields) : Prop :=
  ∀ (d : Type) [Fintype d], 2 ≤ Fintype.card d →
  ∀ σ : ∀ v : S, K →+* closureAt v.val.base, (∀ v x, ‖σ v x‖ = v.val.abv x) →
  ∀ L : ∀ v : S, Matrix d d (closureAt v.val.base),
    (∀ v : S, LinearIndependent (closureAt v.val.base) (L v).row) →
    (∀ v i j, L v i j ∈ H v.val.base) →
    ProductBound S (fun v x i => ‖(L v).mulVec (fun j => σ v (x j)) i‖)

/-- Adelic Subspace Theorem property. -/
def AdelicProperty (H : Fields) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Marks K), AdelicAt S H

theorem ProductBound.strict {S : Marks K} {m : S → (d → K) → d → ℝ}
    (h : ProductBound S m) : ProductConclusion S m := by
  intro ε hε
  obtain ⟨u, hu, hu'⟩ := h ε hε
  exact ⟨u, hu, fun x hx lt => hu' x hx lt.le⟩

theorem AdelicProperty.mono {H H' : Fields}
    (h : AdelicProperty H) (le : H' ≤ H) :
    AdelicProperty H' := by
  intro K _ _ S d _ hd σ hσ L li hL
  exact h K S d hd σ hσ L li (fun v i j => le _ (hL v i j))

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic

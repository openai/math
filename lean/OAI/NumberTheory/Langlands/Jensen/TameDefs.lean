module

public import OAI.NumberTheory.Langlands.BLine.Line
public import OAI.NumberTheory.Langlands.LMS.Defs

/-!
# Tail conditions on primitive families

On an open set. As in Paper 1 Definition calculus:primitives,
we require an exponential moment locally bounded on Berkovich neighborhoods.

We also impose a continuity condition at classical points measured
with arbitrarily large exponents. It is automatic for locally constant
families. A sufficient condition is metric continuity with *all*
exponential moments locally bounded. This weakening of local constancy
implements Paper 1's literal-measurement extension of calculus:jensen,
and the continuity extension in Paper 5.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Jensen

open MeasureTheory Filter Topology BLine

variable {C : Ac} [Tensor C] [Rows C]
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

def ExpBound (μ : Measure ℝ) (c M : ℝ) : Prop :=
  Integrable (fun t ↦ Real.exp (c * |t|)) μ ∧ ∫ t, Real.exp (c * |t|) ∂μ ≤ M

/-- Condition on a single initial generator. -/
structure TameOn (U : Set (BLine K)) {S : LMS C} {A : Row C}
    (x : K → S A) : Prop where
  tail (p) : p ∈ U → ∃ c > 0, ∃ M, ∀ᶠ z in p.cn, ExpBound (displacement 0 (x z)) c M
  small (z) : pt z ∈ U → ∀ c > 0, ∀ M > 1,
    ∀ᶠ y in 𝓝 z, ExpBound (displacement (x z) (x y)) c M

/-- Uniformity over evaluations. -/
structure UniformTameOn (U : Set (BLine K)) {E : Type*} {S : E → LMS C} {A : Row C}
    (x : (e : E) → K → S e A) : Prop where
  tail (p) : p ∈ U → ∃ c > 0, ∃ M, ∀ᶠ z in p.cn, ∀ e,
    ExpBound (displacement 0 (x e z)) c M
  small (z) : pt z ∈ U → ∀ c > 0, ∀ M > 1,
    ∀ᶠ y in 𝓝 z, ∀ e, ExpBound (displacement (x e z) (x e y)) c M

end OAI.NumberTheory.Langlands.Jensen

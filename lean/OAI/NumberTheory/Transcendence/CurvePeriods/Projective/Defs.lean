module

public import OAI.NumberTheory.Transcendence.Arith.Adelic.Defs
public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Marks

/-!
# Projective subspace property

We let the coefficient matrix at place v have entries in a subfield of
`closureAt v.base`, i.e., ℂ at infinity, `PadicAlgCl` at a finite place.
At a finite place this models an algebraic closure of Kᵥ, since Kᵥ is
finite over ℚ_p and embeds isometrically into `PadicAlgCl`
(`OAI.NumberTheory.Transcendence.Arith.Place.Padic`). Heights are in natural log units;
the `h` in the paper equals `projHt` divided by log 2.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith

variable {K : Type} [Field K] [NumberField K]
variable {d : Type} [Fintype d]

/-- Normalized product, `m v x i` denoting the absolute value
of the i-th linear form at v evaluated on x. -/
def normalizedProduct {S : Marks K} (m : S → (d → K) → d → ℝ) (x : d → K) : ℝ :=
  ∏ v : S, ∏ i, (m v x i / supNormAt v.val x) ^ v.val.weight

def ProductConclusion (S : Marks K) (m : S → (d → K) → d → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
  ∃ U : Finset (Submodule K (d → K)), (∀ W ∈ U, W ≠ ⊤) ∧
    ∀ x : d → K, x ≠ 0 →
      normalizedProduct m x < Real.exp (-(Fintype.card d + ε) * projHt x) →
      ∃ W ∈ U, x ∈ W

/-- Coefficient fields: given E at infinity and all algebraic coefficients
at finite places. -/
def coeffFieldAt (E : IntermediateField ℚ ℂ) (b : Option Nat.Primes) :
    IntermediateField ℚ (closureAt b) :=
  Option.rec (motive := fun b => IntermediateField ℚ (closureAt b))
    E (fun _ => algebraicClosure ℚ _) b

def ProjectiveAt (S : Marks K) (E : IntermediateField ℚ ℂ) : Prop :=
  ∀ (d : Type) [Fintype d], 2 ≤ Fintype.card d →
  ∀ σ : ∀ v : S, K →+* closureAt v.val.base, (∀ v x, ‖σ v x‖ = v.val.abv x) →
  ∀ L : ∀ v : S, Matrix d d (closureAt v.val.base),
    (∀ v : S, LinearIndependent (closureAt v.val.base) (L v).row) →
    (∀ v i j, L v i j ∈ coeffFieldAt E v.val.base) →
    ProductConclusion S (fun v x i => ‖(L v).mulVec (fun j => σ v (x j)) i‖)

/-- The property over all number fields. -/
def GeneralProjective (E : IntermediateField ℚ ℂ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Marks K), ProjectiveAt S E

end OAI.NumberTheory.Transcendence.CurvePeriods

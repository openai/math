module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.FieldDifferentials
import OAI.NumberTheory.Transcendence.IteratedPeriods.HodgeTransversality
import OAI.NumberTheory.Transcendence.Groups.RSys.Hom

/-!
# Intrinsic connection

Read `intrinsic` not just for discrepancy as an operator, but
for the connection itself.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.FieldDifferentials

open Groups Matrix OAI.Analysis.MatrixConnection

variable {n : Type} [DecidableEq n] [Fintype n] {ι : Type} [Fintype ι]

/-- Intrinsic covariantDerivative derivative ∇_δ (de Rham coordinates). -/
def intrinsicDerivative (X : HodgeSystem n) (x : ι → ℂ) (c : (ι → ℂ) → Matrix n n ℂ)
    (δ : Derivation ℚ ℂ ℂ) (v : n → ℂ) : n → ℂ :=
  let u := (X.P⁻¹).val *ᵥ v
  X.P.val *ᵥ (δ ∘ u + discrepancy x c δ *ᵥ u)

variable {G : ComparisonGenerators}
variable {X : HodgeSystem n} {x : ι → ℂ} {c : (ι → ℂ) → Matrix n n ℂ}
variable {κ : Type} [Fintype κ] {m : Type} [DecidableEq m] [Fintype m]

omit [Fintype ι] in
lemma intrinsicDerivative_compare (X : HodgeSystem n) (δ : Derivation ℚ ℂ ℂ) (u) :
    intrinsicDerivative X x c δ (X.P.val *ᵥ u) =
      X.P.val *ᵥ (δ ∘ u + discrepancy x c δ *ᵥ u) := by
  unfold intrinsicDerivative
  rw [mulVec_mulVec, Units.inv_mul, one_mulVec]

/-- The intrinsic discrepancy field implies the ∇ itself is intrinsic,
even natural in all Hodge maps (regardless of spreads). -/
theorem ComparisonTheorem.intrinsicDerivative_natural (s : ComparisonTheorem G)
    {Y : HodgeSystem m} {y : κ → ℂ} {d : (κ → ℂ) → Matrix m m ℂ}
    (h : ComparisonGerm G X x c) (k : ComparisonGerm G Y y d)
    {b : Matrix m n ℂ} (hb : X.IsHom Y b)
    (δ : Derivation ℚ ℂ ℂ) (v : n → ℂ) :
    X.dR Y b *ᵥ intrinsicDerivative X x c δ v =
      intrinsicDerivative Y y d δ (X.dR Y b *ᵥ v) := by
  obtain ⟨u, rfl⟩ := msurj_gl X.P v
  have sq (w) : X.dR Y b *ᵥ (X.P.val *ᵥ w) = Y.P.val *ᵥ (b *ᵥ w) := by
    rw [mulVec_mulVec, mulVec_mulVec, X.dR_comm]
  rw [intrinsicDerivative_compare, sq, sq, intrinsicDerivative_compare]
  exact congrArg (Y.P.val.mulVec)
    (covariantVectorDerivative_natural_of_rational δ (s.intrinsic X x c Y y d b h k hb δ) hb.rat u).symm

theorem ComparisonTheorem.intrinsicDerivative_eq (s : ComparisonTheorem G)
    {y : κ → ℂ} {d : (κ → ℂ) → Matrix n n ℂ}
    (h : ComparisonGerm G X x c) (k : ComparisonGerm G X y d) :
    intrinsicDerivative X x c = intrinsicDerivative X y d := by
  funext δ v
  simpa using s.intrinsicDerivative_natural h k X.isHom_id δ v

/-- With a spread, this is the GM connection itself. -/
theorem ComparisonTheorem.intrinsicDerivative_gaussManin (s : ComparisonTheorem G) (h : ComparisonGerm G X x c)
    {K R : Type} [Field K] [Algebra K ℂ] [CommRing R] [Algebra K R] [Algebra.Smooth K R]
    (alg : ∀ k, algebraMap K ℂ k ∈ qbar)
    (A : Matrix n n Ω[R⁄K]) (a : ι → R) (p : R →ₐ[K] ℂ) (hp : x = p ∘ a)
    (flat : HasHorizontalGerm A a p c)
    (δ : Derivation ℚ ℂ ℂ) (v : n → ℂ) :
    intrinsicDerivative X x c δ v = δ ∘ v + connectionOnDerivation alg A p δ *ᵥ v := by
  have e := ((s.periods X x c h).2.gaussManin alg A a p hp flat).2.1 δ
  rw [h.value] at e
  obtain ⟨u, rfl⟩ := msurj_gl X.P v
  rw [intrinsicDerivative_compare]
  exact (covariantVectorDerivative_natural δ e.symm u).symm

end OAI.NumberTheory.Transcendence.IteratedPeriods.FieldDifferentials

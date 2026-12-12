module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.DetectionCoordinates
public import OAI.NumberTheory.Transcendence.IteratedPeriods.IntrinsicConnection
import OAI.NumberTheory.Transcendence.Exponential.Siegel.MatrixAnalytic

/-! # Calculus of Kähler differentials for period comparisons -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.FieldDifferentials

open Groups Matrix KaehlerDifferential
open scoped Matrix.Norms.Elementwise

section MatrixDifferentials

variable {l m n : Type*} {K A : Type*} [Field K] [CommRing A] [Algebra K A]

def leftMulDifferentials [Fintype m] (x : Matrix l m A)
    (y : Matrix m n Ω[A⁄K]) : Matrix l n Ω[A⁄K] :=
  Matrix.of fun i j => ∑ a, x i a • y a j

def rightMulDifferentials [Fintype m] (x : Matrix l m Ω[A⁄K])
    (y : Matrix m n A) : Matrix l n Ω[A⁄K] :=
  Matrix.of fun i j => ∑ a, y a j • x i a

end MatrixDifferentials

/-- AnalyticDisk, analyticity and contraction dictionary. -/
structure DifferentialCalculus : Prop where
  arc {K A : Type} [Field K] [Algebra K ℂ] [CommRing A] [Algebra K A]
    (γ : AnalyticDisk K A) (a : A) :
    HasDerivAt (fun z => γ.point z a) (γ.contractDifferential (D K A a)) 0
  analytic {ι : Type} [Fintype ι] {x : ι → ℂ} {n : Type} [DecidableEq n] [Fintype n]
    (c : (ι → ℂ) → Matrix n n ℂ) :
    AnalyticAt ℂ c x ↔ ∀ i j, AnalyticAt ℂ (fun z => c z i j) x
  eval {K A : Type} [Field K] [Algebra K ℂ] [CommRing A] [Algebra K A]
    (x : AffineComplexPoint K A) (v : PointTangent x) (a : A) : contractTangent x v (D K A a) = v a
  pull {K A : Type} [Field K] [Algebra K ℂ] [CommRing A] [Algebra K A]
    (alg : ∀ k, algebraMap K ℂ k ∈ qbar) (x : AffineComplexPoint K A) :
    ∃ f : Ω[A⁄K] →ₛₗ[x.toRingHom] Ω[ℂ⁄ℚ],
      (∀ a, f (D K A a) = D ℚ ℂ (x a)) ∧ ∀ (δ : Derivation ℚ ℂ ℂ) u,
        δ.liftKaehlerDifferential (f u) = contractTangent x (fieldDerivationTangent alg x δ) u
  left {l m n : Type} [Fintype m] (x : Matrix l m ℂ) (y : Matrix m n Ω[ℂ⁄ℚ])
      (f : Ω[ℂ⁄ℚ] →ₗ[ℂ] ℂ) : (leftMulDifferentials x y).map f = x * y.map f
  right {l m n : Type} [Fintype m] (x : Matrix l m Ω[ℂ⁄ℚ]) (y : Matrix m n ℂ)
      (f : Ω[ℂ⁄ℚ] →ₗ[ℂ] ℂ) : (rightMulDifferentials x y).map f = x.map f * y
  separates (u v : Ω[ℂ⁄ℚ]) :
    (∀ δ : Derivation ℚ ℂ ℂ,
      δ.liftKaehlerDifferential u = δ.liftKaehlerDifferential v) → u = v

/-- Covariant differentiation, change of coordinates, and transcendence degree for a comparison germ. -/
structure IndividualComparison (G : ComparisonGenerators) {n : Type} [DecidableEq n] [Fintype n] (X : HodgeSystem n)
    {ι : Type} [Fintype ι] (x : ι → ℂ) (c : (ι → ℂ) → Matrix n n ℂ) : Prop where
  parameters {K A κ : Type} [Field K] [Algebra K ℂ] [CommRing A] [Algebra K A]
    (alg : ∀ k, algebraMap K ℂ k ∈ qbar) (p : AffineComplexPoint K A) (a : ι → A) (hp : x = p ∘ a)
    (b : κ → A) (det : ∀ v : PointTangent p, (∀ j, v (b j) = 0) → ∀ t, v t = 0) :
    (mumfordTateDimension X : Cardinal) ≤ Algebra.trdeg ℚ (periodField X (p ∘ b))
  connection {K A : Type} [Field K] [Algebra K ℂ] [CommRing A] [Algebra K A] [Algebra.Smooth K A]
    (alg : ∀ k, algebraMap K ℂ k ∈ qbar) (p : AffineComplexPoint K A) (a : ι → A) (hp : x = p ∘ a)
    (ω : Matrix n n Ω[A⁄K]) (flat : HasHorizontalGerm ω a p c) (δ : Derivation ℚ ℂ ℂ) (v : n → ℂ) :
    intrinsicDerivative X x c δ v = δ ∘ v + connectionOnDerivation alg ω p δ *ᵥ v
  natural {m : Type} [DecidableEq m] [Fintype m] {κ : Type} [Fintype κ]
    {Y : HodgeSystem m} {y : κ → ℂ} {d} (k : ComparisonGerm G Y y d) {b : Matrix m n ℂ}
    (hb : X.IsHom Y b) (δ : Derivation ℚ ℂ ℂ) (v : n → ℂ) :
    X.dR Y b *ᵥ intrinsicDerivative X x c δ v = intrinsicDerivative Y y d δ (X.dR Y b *ᵥ v)
  same {κ : Type} [Fintype κ] {y : κ → ℂ} {d} (k : ComparisonGerm G X y d) :
    intrinsicDerivative X x c = intrinsicDerivative X y d

private lemma eq_of_derivation_lifts_eq (u v : Ω[ℂ⁄ℚ])
    (h : ∀ δ : Derivation ℚ ℂ ℂ,
      δ.liftKaehlerDifferential u = δ.liftKaehlerDifferential v) : u = v := by
  apply (Module.Free.chooseBasis ℂ Ω[ℂ⁄ℚ]).eval_injective
  refine LinearMap.ext fun f => ?_
  obtain ⟨δ, rfl⟩ := (linearMapEquivDerivation ℚ ℂ).symm.surjective f
  exact h δ

open Matrix in
lemma DifferentialCalculus.holds : DifferentialCalculus where
  arc := AnalyticDisk.hasDerivAt_contractDifferential
  analytic _ := MatrixAnalytic.analyticAt_matrix_iff
  eval := contractTangent_D
  separates := eq_of_derivation_lifts_eq
  left x y f := by
    ext
    simp only [leftMulDifferentials, map_apply, of_apply, map_sum, map_smul, smul_eq_mul, mul_apply]
  right x y f := by
    ext
    simp only [rightMulDifferentials, map_apply, of_apply, map_sum, map_smul, smul_eq_mul, mul_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  pull {K A} _ _ _ _ alg x := by
    -- Solve for pullback using its contractions, which detect equality.
    have slice (u : Ω[A⁄K]) :
        ∃ y : Ω[ℂ⁄ℚ], ∀ δ : Derivation ℚ ℂ ℂ,
          δ.liftKaehlerDifferential y = contractTangent x (fieldDerivationTangent alg x δ) u := by
      have hu : u ∈ Submodule.span A (Set.range (D K A)) := by
        rw [span_range_derivation]; trivial
      induction hu using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨a, rfl⟩ := h
        refine ⟨D ℚ ℂ (x a), fun δ => ?_⟩
        rw [Derivation.liftKaehlerDifferential_comp_D, contractTangent_D]; rfl
      | zero => exact ⟨0, fun _ => by rw [map_zero, map_zero]⟩
      | add _ _ _ _ h k =>
        obtain ⟨y,hy⟩ := h
        obtain ⟨z,hz⟩ := k
        exact ⟨y + z, fun _ => by rw [map_add, map_add, hy, hz]⟩
      | smul a u _ h =>
        obtain ⟨y,hy⟩ := h
        exact ⟨x a • y, fun _ => by rw [map_smul, LinearMap.map_smulₛₗ, hy]; rfl⟩
    choose f hf using slice
    let L : Ω[A⁄K] →ₛₗ[x.toRingHom] Ω[ℂ⁄ℚ] := {
      toFun := f
      map_add' := fun _ _ => eq_of_derivation_lifts_eq _ _ fun _ => by rw [hf, map_add, map_add, hf, hf]
      map_smul' := fun _ _ => eq_of_derivation_lifts_eq _ _ fun _ => by rw [hf, LinearMap.map_smulₛₗ, map_smul, hf]
    }
    refine ⟨L, fun a => ?_, fun δ u => hf u δ⟩
    change f (D K A a) = _
    refine eq_of_derivation_lifts_eq _ _ fun δ => ?_
    rw [hf, contractTangent_D, Derivation.liftKaehlerDifferential_comp_D]; rfl

lemma IndividualComparison.of_comparison {G : ComparisonGenerators} (s : ComparisonTheorem G)
    {ι : Type} [Fintype ι] {x : ι → ℂ} {n : Type} [DecidableEq n] [Fintype n] {X : HodgeSystem n} {c}
    (h : ComparisonGerm G X x c) : IndividualComparison G X x c where
  parameters alg p a hp b det := by
    subst x
    exact s.transcendence_parameters alg p a h b det
  connection alg p a hp ω flat := s.intrinsicDerivative_gaussManin h alg ω a p hp flat
  natural k := s.intrinsicDerivative_natural h k
  same k := s.intrinsicDerivative_eq h k

end OAI.NumberTheory.Transcendence.IteratedPeriods.FieldDifferentials

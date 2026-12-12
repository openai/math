module

public import OAI.NumberTheory.Transcendence.PadicLogarithms.Theorems
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Regulators

/-! # Algebraic independence of p-adic logarithms -/

public section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open PadicComplex MvPolynomial NumberField

attribute [local instance 2000] Valued.completable

theorem algebraicIndependent_logarithms :
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) → LinearIndependent ℚ (log ∘ a) →
    AlgebraicIndependent (cpAlg p) (log ∘ a) :=
  Independence.assembled

theorem logarithmRelationIdeal :
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) →
    RingHom.ker (aeval (R := cpAlg p) (log ∘ a)) =
      Ideal.span {A | ∃ n : ι → ℤ, A = ∑ i : ι, (n i : MvPolynomial ι (cpAlg p)) * X i ∧
        ∃ m : ℕ, 0 < m ∧ ∃ z : ℤ, (∏ i, a i ^ n i)^m = (p : ℂ_[p]) ^ z} :=
  Relations.assembled

theorem logarithmMeasure :
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Finite ι] (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) → LinearIndependent ℚ (log ∘ a) →
    ∀ k : ℕ, 2 ≤ k → ∃ C > (0 : ℝ), ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H →
      ∀ A : MvPolynomial ι ℤ, A ≠ 0 → A.totalDegree ≤ k → (∀ m, ‖AddMonoidAlgebra.coeff A m‖ ≤ H) →
        aeval (log ∘ a) A ≠ 0 ∧
        -Real.logb 2 ‖aeval (log ∘ a) A‖ ≤ (2 : ℝ) ^ (Real.logb 2 H ^ C) :=
  MeasureBound.assembled

theorem fourExponentials :
  ∀ (p : ℕ) [Fact p.Prime] (x y : Fin 2 → ℂ_[p]),
    LinearIndependent ℚ x → LinearIndependent ℚ y →
    (∀ i j, ‖x i * y j‖ < expRadius p) →
    ∃ i j, Transcendental ℚ (NormedSpace.exp (x i * y j)) :=
  FourExponentials.assembled

attribute [local instance 2000] AddCommGroup.toAddCommMonoid

theorem leopoldt :
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
    (ι : Type) [Fintype ι] (ε : ι → (𝓞 F)ˣ)
    (B : Module.Basis ι ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F))),
    (∀ i, Additive.ofMul (QuotientGroup.mk (ε i)) = B i) →
    (Matrix.of fun (σ : F →ₐ[ℚ] ℂ_[p]) i => log (σ (ε i))).rank = Units.rank F :=
  Leopoldt.assembled

theorem grossKuzmin : GrossKuzmin :=
  OAI.NumberTheory.Transcendence.PadicLogarithms.GrossKuzmin.assembled

open Classical in
/-- The logarithms of the local norms of p-units span the sum-zero hyperplane. -/
theorem grossKuzmin_localNormLog (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (x : PrimeAbove F p → ℚ_[p]) :
    let logNorm (u : F) (v : PrimeAbove F p) : ℚ_[p] :=
      Classical.epsilon fun y =>
        algebraMap ℚ_[p] ℂ_[p] y =
          ∑ᶠ σ : F →+* ℂ_[p],
            if ∀ a : 𝓞 F, ‖σ (a : F)‖ < 1 ↔ a ∈ v.val.asIdeal then
              PadicComplex.log (σ u)
            else 0
    x ∈ Submodule.span ℚ_[p] (Set.range
      (fun u : (Algebra.adjoin (𝓞 F) {(p : F)⁻¹})ˣ => logNorm (u.val : F))) ↔
    ∑ᶠ v, x v = 0 := by
  have h := grossKuzmin_localNormLog_of_completion GrossKuzmin.assembled F p x
  unfold localNormLog embeddingLogSum at h
  exact h

end OAI.NumberTheory.Transcendence.PadicLogarithms

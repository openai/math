module

public import OAI.NumberTheory.ShaAV.Seed.Sec
public import OAI.NumberTheory.ShaAV.AG.CI.Basic
public import OAI.NumberTheory.ShaAV.Mark.Jet
public import OAI.NumberTheory.ShaFiniteness.Pad.API

@[expose] public section
noncomputable section

namespace SAV.Mark

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter MvPowerSeries

variable [NNData]

/-- Local interpolation results at good places. -/
class Lifting : Prop where
  /-- At one marked point, prescribe an integral packet over the field of
  definition. A mere additive constant in the degree suffices. -/
  solveMarks (X : AV) [X.Standard] [X.Algebraic] (hg : 0 < X.g) :
    ∃ C : ℕ, ∀ᶠ p in cofinite, ∀ (v : Pad p) (K : Amb), X.Defined K →
    ∀ m L : ℕ, 0 < m → m + C ≤ L →
    ∀ z : X, X.Rat K z → ∀ i, X.Peak (.fin v) z i →
    ∀ b : MvPowerSeries (Fin X.g) ℂ,
    (∀ β, coeff β b ∈ K) → (∀ β, ‖v (coeff β b)‖ ≤ 1) →
    ∃ t : X → ℂ, t ∈ X.forms L ∧ Covariant X.act K t ∧
      (∀ x, X.fee 1 L (.fin v) t x ≤ 1) ∧
      ∀ β, Finsupp.weight X.wt β ≤ m * X.e →
        coeff β (jet X z i L t) = coeff β b
  /-- Control smallness on a tube by finitely many linear observations.
  Their number depends only on precision and dimension. -/
  observations (X : AV) [X.Standard] [X.Algebraic] :
    ∀ᶠ p in cofinite, ∀ (v : Pad p) (K : Amb), X.Defined K →
    ∀ (n L : ℕ) (z : X), X.Rat K z →
    ∃ φ : Fin (n ^ X.g) → (X.forms L →ₗ[ℂ] ℂ),
      (∀ f, Covariant X.act K (f : X.forms L) → ∀ i, φ i f ∈ K) ∧
      ∀ f : X.forms L, (∀ x, X.fee 1 L (.fin v) f x ≤ 1) →
        (∀ i, ‖v (φ i f)‖ ≤ 1) ∧
        ((∀ i, ‖v (φ i f)‖ ≤ (p.val : ℝ)⁻¹ ^ n) →
          ∀ x, X.chord (.fin v) x z ≤ (p.val : ℝ)⁻¹ →
          X.fee 1 L (.fin v) f x ≤ (p.val : ℝ)⁻¹ ^ n)

/-- Output guarantee for a tuple of sections. -/
structure Success (X : AV) {p : Nat.Primes} (v : Pad p) (K : Amb) (m L : ℕ)
    {ι : Type} (z : ι → X) (f : Fin X.g → X → ℂ) : Prop where
  transverse : X.Transverse L f
  count (j : ι) :
    {x ∈ zeros f | X.chord (.fin v) x (z j) < 1}.ncard = X.e * m ^ X.g
  fixed : K ≤ padAlg v → ∀ x ∈ zeros f, X.Rat (padAlg v) x →
    ∀ g ∈ inertia v, Fixes g K → X.act g x ∈ zeros f → X.act g x = x

/-- Local targets at large primes. -/
class Target : Prop where
  /-- Use one or two marks. For one mark, an additive constant of degree
  slack suffices. In either case we require the prime to be large enough
  polynomially in section degree `L`.

  Global accuracy required of the perturbation is only one digit.
  Higher precision is required only on the small tubes. -/
  target (X : AV) [X.Standard] [X.Algebraic] (hg : 0 < X.g) :
    ∃ C : ℕ, ∀ (m L : ℕ), 0 < m →
    ∀ (ι : Type) [Fintype ι],
    ((Fintype.card ι ≤ 1 ∧ m + C ≤ L) ∨ (Fintype.card ι ≤ 2 ∧ (m+1) * C ≤ L)) →
    ∀ (p : Nat.Primes), (L+2)^C ≤ p.val →
    ∀ (v : Pad p) (K : Amb), X.Defined K →
    ∀ z : ι → X, (∀ j, X.Rat K (z j)) →
    (∀ j k, j ≠ k → X.chord (.fin v) (z j) (z k) = 1) →
    ∃ t : Fin X.g → X → ℂ,
      (∀ i, t i ∈ X.forms L) ∧ (∀ i, Covariant X.act K (t i)) ∧
      (∀ i x, X.fee 1 L (.fin v) (t i) x ≤ 1) ∧
      ∀ f : Fin X.g → X → ℂ, (∀ i, f i ∈ X.forms L) →
      (∀ i x, X.fee 1 L (.fin v) (f i - t i) x ≤ (p.val : ℝ)⁻¹) →
      (∀ i j x, X.chord (.fin v) x (z j) ≤ (p.val : ℝ)⁻¹ →
        X.fee 1 L (.fin v) (f i - t i) x ≤ (p.val : ℝ)⁻¹ ^ (m * X.e + 1)) →
      Success X v K m L z f

end SAV.Mark

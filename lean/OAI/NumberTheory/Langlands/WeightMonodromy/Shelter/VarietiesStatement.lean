module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Textbook.EtaleStatement
public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Formula
public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Sound
public import OAI.NumberTheory.Langlands.Jordan.Filtration
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# A front door to weight-monodromy for smooth proper varieties

`Statement` is a compact specification of Paper VII, `cor:varieties`.

Uses functor-of-points schemes. Cohomology and WD specified via
`Textbook` (injective resolutions), `Standard` (period rings), and
`Sound` (Deligne/Fontaine constructions, over algebraically closed
coefficients), not additional hypotheses.

We borrow the Charter packaging: we get a site (use its field,
residue size, Weil group), vista (local WD dictionary), etc.
All existential. The site comes with auxiliary labels like some
number field place; one needn't give them any arithmetical meaning here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Shelter

open Charter AlgebraicGeometry.Langlands.EtaleTheory AG
open CategoryTheory Opposite
open scoped TensorProduct

set_option autoImplicit false

/-- Background guarantees on the algebraic closures in use. -/
def Closures : Prop :=
  ∀ (L : Type) [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L],
    IsAlgClosure L (AlgClosure L) ∧ Isometry (algebraMap L (AlgClosure L))

section

variable {F : Type} [Field F] [NumberField F] {v : FinPlace F}

/-- Weil group with arithmetic degree. -/
structure Weil (p : ℕ) (s : Charter.Site v) : Prop where
  prime : v.p.val = p
  residue : v.q = Nat.card (IsLocalRing.ResidueField
    (NormedField.valuation.valuationSubring : ValuationSubring s.K))
  size : 1 < v.q
  injective : Function.Injective s.send
  add (w w') : s.deg (w * w') = s.deg w + s.deg w'
  surjective : Function.Surjective s.deg
  degree (g : AbsGal s.K) (d : ℕ) :
    (∃ w, s.send w = g ∧ s.deg w = d) ↔
      ∀ x : AlgClosure s.K, ‖x‖ ≤ 1 → ‖g x - x ^ (v.q ^ d)‖ < 1

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- Pair is well-formed; absolute values and integrality as specified. -/
structure Weight (s : Charter.Site v) (D : Pair (QpBar ℓ) s.W) (i : ℕ) : Prop where
  nilpotent : IsNilpotent D.N
  relation (w x) : D.r.ρ w (D.N x) = (v.q : QpBar ℓ) ^ s.deg w • D.N (D.r.ρ w x)
  kernel : ∃ U : Set (AbsGal s.K), IsOpen U ∧ 1 ∈ U ∧
    ∀ w, s.deg w = 0 → s.send w ∈ U → ∀ x, D.r.ρ w x = x

  monodromy : ∃! M, Jordan.IsMonodromyFiltration D.N M
  stable (M) : Jordan.IsMonodromyFiltration D.N M →
    ∀ w j, ∀ x ∈ M j, D.r.ρ w x ∈ M j
  eigenvalue (M) : Jordan.IsMonodromyFiltration D.N M →
    ∀ w, 0 < s.deg w → ∀ j (a : QpBar ℓ),
      ∀ x ∈ M j, x ∉ M (j-1) → D.r.ρ w x - a • x ∈ M (j-1) →
        a ≠ 0 ∧ IsAlgebraic ℚ a ∧
        (∀ z : ℂ, Polynomial.aeval z (minpoly ℚ a) = 0 →
          ‖z‖ = (v.q : ℝ) ^ (-(s.deg w : ℝ) * ((i : ℝ) + j) / 2)) ∧
        IsIntegral ℤ a⁻¹ ∧
        IsIntegral ℤ ((v.q : QpBar ℓ) ^ (s.deg w * (i : ℤ)) * a)

end

/-- Representation on geometric cohomology (extending coefficients).
Use `AlgClosure L` as algebraic closure of `K` via `e`. -/
def Realizes (C : Cohomology) {K L : Type} [Field K] [Field L] (e : K ≃+* L)
    {X : Space ℤ} (f : X ⟶ spec K) (i : ℕ)
    {ℓ : ℕ} [Fact ℓ.Prime] (R : GaloisRep ℓ L) : Prop :=
  ∃ (Y : Space ℤ) (a : Y ⟶ X) (b : Y ⟶ spec (AlgClosure L)),
    IsPullback a b f (sp ((algebraMap L _).comp e)) ∧
    FiniteDimensional ℚ_[ℓ] ((C.H ℓ i).obj (op Y)) ∧
    ∃ t : (QpBar ℓ ⊗[ℚ_[ℓ]] (C.H ℓ i).obj (op Y)) ≃ₗ[QpBar ℓ] R,
      ∀ g : AbsGal L, ∃ j : Y ⟶ Y, j ≫ a = a ∧ j ≫ b = b ≫ sp g ∧
        ∀ x, t (1 ⊗ₜ ((C.H ℓ i).map j.op x)) = R.ρ g (t (1 ⊗ₜ x))

/-- Conclusions, uniformly in two primes. -/
def Conclusions (C : Cohomology) (b : ∀ ℓ : ℕ, [Fact ℓ.Prime] → Beaker ℓ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K],
    ∃ (F : Type) (_ : Field F) (_ : NumberField F)
      (v : FinPlace F) (s : Charter.Site v) (e : K ≃+* s.K),
      Isometry (fun z => e (algebraMap ℚ_[p] K z)) ∧
      Weil p s ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ u : Vista ℓ s, Sound (b ℓ) u ∧
        ∀ (X : Space ℤ) (f : X ⟶ spec K), Smooth f → Proper f →
          ∀ i, ∃ R : GaloisRep ℓ s.K,
            Realizes C e f i R ∧ u.good R ∧ Weight s (u.wd R) i

/-- Paper VII, smooth proper varieties. -/
def Statement : Prop :=
  Closures ∧
  ∃ (C : Cohomology) (b : ∀ ℓ : ℕ, [Fact ℓ.Prime] → Beaker ℓ),
    Textbook C ∧ (∀ (ℓ : ℕ) [Fact ℓ.Prime], Standard (b ℓ)) ∧ Conclusions C b

end OAI.NumberTheory.Langlands.WeightMonodromy.Shelter

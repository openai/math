module

public import Mathlib.FieldTheory.Relrank
public import OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Sheets

/-!
# Effective Kummer and cyclotomic orbits

The affine argument in the appendix of *Schanuel's conjecture and the field
differentials of periods* (`sec:Affine`) uses orbits on approximating sheets.
This interface supplies elementary estimates specialized to Kummer systems,
in place of invoking the general orbit theorem (`thm:Norbit`). It builds
on Kummer theory already used in `OAI.NumberTheory.Transcendence.PadicLogarithms.Kummer` (for number fields,
without estimates).

* Input: independent coordinates `A`, sheet field `F` finite over `ℚ(A)`, Kummer
  parameters `y` of low complexity.
* Output: a multiplicatively independent subtuple indexed by `J`,
  a small symbolic description of every other Kummer parameter in terms of the
  basis ones, and uniform Kummer+cyclotomic openness at powers of two for
  the basis parameters.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Orbit

/-- Conclusion for the given field, tuple and proposed basis. -/
structure Chart {I : Type}
    (F : IntermediateField ℚ ℂ) (y : I → ℂ) (J : Finset I) (R : ℕ) : Prop where
  /-- Multiplicative independence on the basis. -/
  independent : ∀ e : J → ℤ, ∏ j : J, y j ^ e j = 1 → e = 0
  /-- Every parameter belongs to the division hull, with small exponents. -/
  express : ∀ i, ∃ d : ℕ, 0 < d ∧ d ≤ R ∧
    ∃ e : J → ℤ, (∀ j, (e j).natAbs ≤ R) ∧ y i ^ d = ∏ j : J, y j ^ e j
  /-- Galois over `F` realizes all shifts and scalings trivial modulo a small
  power of two. -/
  galois : ∃ b : ℕ, 2 ^ b ≤ R ∧ ∀ n : ℕ, ∀ z : J → ℂ,
    (∀ j, z j ^ (2 ^ n : ℕ) = y j) →
    ∀ c : ℕ, c ≡ 1 [MOD 2 ^ b] → ∀ ζ : J → ℂ, (∀ j, ζ j ^ (2 ^ n : ℕ) = 1) →
    ∃ σ : Gal(ℂ/F), (∀ ξ : ℂ, ξ ^ (2 ^ n : ℕ) = 1 → σ ξ = ξ ^ c) ∧
      ∀ j, σ (z j) = z j * ζ j ^ (2 ^ b : ℕ)

/-- Estimates polynomial in the complexity bound. -/
class Estimates : Prop where
  exists_chart (m : ℕ) (I : Type) [Fintype I] :
    ∃ C : ℕ, ∀ (H : ℕ) (A : Fin m → ℂ) (F : IntermediateField ℚ ℂ)
      (y : I → ℂ),
    2 ≤ H →
    AlgebraicIndependent ℚ A →
    IntermediateField.adjoin ℚ (Set.range A) ≤ F →
    (IntermediateField.adjoin ℚ (Set.range A)).relrank F ≤ H →
    (∀ i, y i ∈ F) → (∀ i, y i ≠ 0) → (∀ i, PolynomialGap.SizedRoot A H (y i)) →
    ∃ J, Chart F y J (H ^ C)

end OAI.NumberTheory.Transcendence.Schanuel.Orbit

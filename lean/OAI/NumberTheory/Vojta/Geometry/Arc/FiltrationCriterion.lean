module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Arc tests and cheap filtrations: statement

Algebraic heart of the ordinary-arc argument replacing the cotangent positivity
input [L §5]. Internal lemma, in terms of arc coordinates and local substitutions.
-/

@[expose] public section

namespace OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration

open MvPolynomial

noncomputable section

variable {F : Type} [Field F] {V : Type}

abbrev Poly (N r : ℕ) (F : Type) [Field F] := MvPolynomial (Fin N × Fin r) F

def wt {N r : ℕ} (a : Fin N × Fin r) : ℕ := a.1.val + 1

/-- Basic height budget, effective and cofinal. -/
structure Budget (O : V → ValuationSubring F) (h : V → F) : Prop where
  ne (v) : h v ≠ 0
  integral (v) : h v ∈ O v
  big (x : F) : ∃ (e : ℕ) (c : F), c ≠ 0 ∧
    ∀ v, h v ^ e * c ∈ O v ∧ h v ^ e * c * x ∈ O v

/-- Arc test of length `N` and rank `r`.
Arc variables are indexed by `(ℓ,i)` with weight ℓ+1; `coords` are series to order
`N` included (entries past that unused). `D` controls shortness: high order means
order n with D n > N. The expansion from global to local variables `images` must
be homogeneous with linear part (on each level) triangular with constant diagonal
data (`diag` does not depend on level). Locally one can choose a boundary coordinate
with nonzero constant term, integral after division by this term. -/
structure Test (O : V → ValuationSubring F) (h : V → F) (N r D : ℕ)
    (diag : V → Fin r → F) where
  images : V → Fin N × Fin r → Poly N r F
  images_hom (v a) : IsWeightedHomogeneous wt (images v a) (wt a)
  images_tri (v ℓ i j) (hji : j < i) : (images v (ℓ, i)).coeff (Finsupp.single (ℓ, j) 1) = 0
  images_diag (v ℓ i) : (images v (ℓ, i)).coeff (Finsupp.single (ℓ, i) 1) = diag v i
  ι : Type
  boundary : Set ι
  coords : ι → ℕ → Poly N r F
  coords_hom (i n) (hn : n ≤ N) : IsWeightedHomogeneous wt (coords i n) n
  generates (A : Subalgebra F (Poly N r F))
    (gen : ∀ i n, n ≤ N → coords i n ∈ A) (a) : X a ∈ A
  coords_cost (i n) (hn : n ≤ N) (v d) :
    h v * (aeval (images v) (coords i n)).coeff d ∈ O v
  coords_local (v) : ∃ i ∈ boundary, ∃ b : F, b ≠ 0 ∧ coords i 0 = C b ∧
    ∀ n ≤ N, ∀ d, (aeval (images v) (coords i n)).coeff d / b ∈ O v
  /-- Any nonzero specialization with high coefficients all zero has a
  simultaneous zero of the boundary coordinates (including basepoint zeros). -/
  arc (E : Type) [Field E] [IsAlgClosed E] [Algebra F E] (x : Fin N × Fin r → E)
      (hx : x ≠ 0) (high : ∀ i n, n ≤ N → N < D * n → aeval x (coords i n) = 0) :
    ∃ t : E, ∀ i ∈ boundary, ∑ n ∈ Finset.range (N+1), aeval x (coords i n) * t ^ n = 0

/-- Tests of every length force non-negativity of determinant up to arbitrarily
small height cost (`1/k`, in denominator-cleared form). -/
def FiltrationDeterminantBound : Prop :=
  ∀ {F V : Type} [Field F] (O : V → ValuationSubring F) (h : V → F), Budget O h →
  ∀ (r D : ℕ) (diag : V → Fin r → F),
  (∀ N : ℕ, 0 < N → Nonempty (Test O h N r D diag)) →
  ∀ k : ℕ, ∃ m : ℕ, 0 < m ∧ ∃ c : F, c ≠ 0 ∧
    ∀ v, (h v * (∏ i, diag v i)^k)^m * c ∈ O v

end
end OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration

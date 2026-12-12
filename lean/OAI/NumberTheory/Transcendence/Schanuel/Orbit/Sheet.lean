module

public import OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Sheets
public import Mathlib.FieldTheory.Relrank

/-!
# Kummer orbits on approximating sheets

Here is our sheet comparison interface, tailored to the affine argument
for logarithms. Think of the affine subgroup in the appendix as a
plane through zero (use coordinates `(a - 1, b)` on the affine group,
with `a` associated to the `τ` component). The plane is encoded here via
the matrix `W`.

* Logarithm vector lies on plane by definition; the substitute comparison
  vector lies on it too by the gap argument.
* On a grid in the plane, we give returns at the center to arbitrarily
  deep finite levels, by Kummer theory. No second (coarser) approximation
  scale is needed for logarithms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Orbit

open PolynomialGap Metric Filter

variable {ι : Type}

/-- Indexing the pivot coordinates. -/
def col (J : Finset ι) : Option (↥J) → Option ι := Option.map Subtype.val

local notation "τ" => 2 * (Real.pi : ℂ) * Complex.I

variable {t : Type} {m : ℕ} [Fintype t] {x : t → ℂ} {idx : Fin m → t}

/-- One of the resulting orbit charts at a favorable scale.
`z` and `y` are slots in the joint sheet tuple; `none` denotes
the `τ` component. `R` bounds the plane coefficients. -/
structure SheetOrbit (S : Family x idx) (z y : Option ι → t) (n R : ℕ) where
  J : Finset ι
  p : ℕ
  pos : 0 < p
  even : Even p
  bound : p ≤ R
  W : Matrix (Option ι) (Option (↥J)) ℤ
  height (i j) : (W i j).natAbs ≤ R
  pivot (j) : W (col J j) j = p
  offdiag {j j'} : j ≠ j' → W (col J j) j' = 0
  L : (Fin m → ℂ) → Option ι → ℂ
  analytic (i) : AnalyticOnNhd ℂ (fun A ↦ L A i) (ball (x ∘ idx) (S.r n))
  exponential {A} : A ∈ ball (x ∘ idx) (S.r n) → ∀ i, Complex.exp (L A i) = S.w n A (y i)
  period {A} : A ∈ ball (x ∘ idx) (S.r n) → L A none = τ
  close {A} : A ∈ ball (x ∘ idx) (S.r n) → ∀ i,
    dist (L A i) (x (z i)) ≤ Real.exp (- ((S.k n : ℝ) ^ (1 + S.ξ / 2)))
  logs {A} : A ∈ ball (x ∘ idx) (S.r n) → ∀ i,
    (p : ℂ) * L A i = ∑ j, (W i j : ℂ) * L A (col J j)
  algebraic {A} : A ∈ ball (x ∘ idx) (S.r n) → ∀ i,
    (p : ℂ) * S.w n A (z i) = ∑ j, (W i j : ℂ) * S.w n A (z (col J j))
  /-- At the center `x ∘ idx`, loops with prescribed inverse-affine
  action on zero. -/
  loop (u : Option (↥J) → ℤ) (d : ℕ) :
    ∃ σ : Gal(ℂ/ℚ), (∀ i, σ (S.w n (x ∘ idx) i) = S.w n (x ∘ idx) i) ∧
      ∀ i, σ (Complex.exp ((L (x ∘ idx) i + τ * (W.mulVec u i : ℂ)) / 2 ^ d)) =
        Complex.exp (L (x ∘ idx) i / 2 ^ d)

/-- At all sufficiently large scales, an orbit chart, with plane
coefficients polynomial in the sheet complexity. -/
class SheetOrbits : Prop where
  has {ι t : Type} [Fintype ι] [Fintype t] {x : t → ℂ}
      {m : ℕ} {idx : Fin m → t} (S : Family x idx) (z y : Option ι → t)
      (period : x (z none) = τ)
      (he : ∀ i, Complex.exp (x (z i)) = x (y i)) :
    ∃ C : ℕ, ∀ᶠ n in atTop, Nonempty (SheetOrbit S z y n ((2 * S.H n) ^ C))

end OAI.NumberTheory.Transcendence.Schanuel.Orbit

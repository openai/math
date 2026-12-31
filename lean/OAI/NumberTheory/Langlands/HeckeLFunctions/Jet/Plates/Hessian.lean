module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Rectangle
public import OAI.NumberTheory.Langlands.ED.EulerDefs

/-!
# Gram and skew readings of a unary family
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open ED
open scoped ComplexConjugate

/-- Coefficient readings of one unary family: its internal Hermitian
Gram (linear first) and skew Gram. -/
structure Plates (d : ℕ) where
  gram : (Stamp d → ℂ) → (Stamp d → ℂ) → ℂ
  omega : (Stamp d → ℂ) → (Stamp d → ℂ) → ℂ

namespace Plates

variable {d : ℕ}

/-- Complex coordinate row. -/
def rowC (i : Stamp d) : Stamp d → ℂ := GaussRat.toComplex ∘ stampRow i

theorem rowC_eq_single (i : Stamp d) : rowC i = Pi.single i 1 := by
  ext j : 1
  simp only [rowC, stampRow, Function.comp_apply, Pi.single_apply]
  split <;> simp

variable (p q : Plates d)

/-- Quaternionic contraction across two pairs of rows. -/
def contraction (x y u v : Stamp d → ℂ) : ℝ :=
  (p.gram x u * conj (q.gram y v) +
    p.omega x u * conj (q.omega y v)).re

/-- Values at the probing row. -/
def beta (c : Dial) (s : Bool) (r : Fin d) : ℝ :=
  let x := rowC (some (s,r))
  let u := rowC (none : Stamp d)
  (c.a : ℝ) * c.b * p.contraction q x x u u +
    ((c.b : ℝ)^2 - (c.a : ℝ)^2) / 4 * (p.gram x x * q.gram u u - p.gram u u * q.gram x x).re

end Plates
end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

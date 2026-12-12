module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fin.VecNotation

/-!
# The four-term first-order curve test

This is the test described in the proof of the proposition at paper lines 5795ff., on the
affine chart where the first coordinate is one. Applied to a normalized irreducible equation
of a curve not at the boundary. Genus option `g` is zero or one, `m` is the plane degree, and
`r` the number of marks expected on the normalization. All the conditions in `test`, when
`g m r` and polynomial are fixed, are first-order in field operations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

open scoped Classical

variable {k : Type} [Field k]

/-- Admissible source type (line or smooth cubic). -/
def Source (g : ℕ) (a b : k) : Prop :=
  g = 0 ∨ g = 1 ∧ 4 * a^3 + 27 * b^2 ≠ 0

/-- Point on the source: `0` codes infinity, `![1, x, y]` codes an affine point. -/
def On (g : ℕ) (a b : k) (p : Fin 3 → k) : Prop :=
  p = 0 ∨ p 0 = 1 ∧ (if g = 0 then p 2 = 0 else p 2 ^ 2 = p 1 ^ 3 + a * p 1 + b)

/-- Cubic list has no term of order one. -/
def Valid (g j : ℕ) : Prop := g = 0 ∨ j ≠ 1

/-- Term with pole of order `j` at infinity (for valid `j`). -/
def term (g j : ℕ) (x y : k) : k :=
  if g = 0 then x^j else if j%2 = 0 then x^(j/2) else x^((j-3)/2)*y

/-- Term interpreted as section of the line bundle for `m∞` (used for `j ≤ m`). -/
def wt (g m j : ℕ) (p : Fin 3 → k) : k :=
  if Valid g j then (if p 0 = 0 then if j = m then 1 else 0 else term g j (p 1) (p 2)) else 0

/-- Evaluation of section in this presentation. -/
def ev (g : ℕ) {m : ℕ} (s : Fin (m+1) → k) (p : Fin 3 → k) : k :=
  ∑ j, s j * wt g m j p

/-- Conditions on four section evaluations. -/
def Conditions (S : (Fin 3 → k) → Prop) (r : ℕ) (f : MvPolynomial (Fin 2) k)
    (v : Fin 4 → (Fin 3 → k) → k) : Prop :=
  (∀ p, S p → (∑ i, v i p) = 0) ∧
  (∀ p, S p → ∃ i, v i p ≠ 0) ∧
  (∀ i, ∃ p, S p ∧ v i p ≠ 0) ∧
  (∀ p, S p → v 0 p ≠ 0 → f.eval ![v 1 p / v 0 p, v 2 p / v 0 p] = 0) ∧
  (∃ mark : Fin r → Fin 3 → k, Function.Injective mark ∧
    ∀ p, (∃ j, mark j = p) ↔ S p ∧ ∃ i, v i p = 0)

/-- The test: exhibit admissible source and four sections as specified. -/
def test (g m r : ℕ) (f : MvPolynomial (Fin 2) k) : Prop :=
  ∃ a b : k, Source g a b ∧ ∃ s : Fin 4 → Fin (m+1) → k,
    Conditions (On g a b) r f (fun i => ev g (s i))

end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

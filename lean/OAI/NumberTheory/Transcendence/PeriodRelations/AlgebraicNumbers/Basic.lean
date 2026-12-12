module

public import OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers.PowerBasis
public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Computation

/-! # Internal polytime representations of algebraic numbers

Primary types ℂ, ℝ; represented precisely on algebraic numbers.
Compact encoding for iterations; size equivalent, polynomially,
to minimal polynomial degree + absolute log height. Algorithms
bridge to/from external BoxCode/Coord encodings.

Number fields represented using a primitive element (not bounded
canonically; for iterations keep track of generator).

Use `IntermediateField ℚ ℂ` for number fields in applications
(`[NumberField K]`); `ℝ` also supported. Use `SmallField K` if
merely assuming a polynomial degree bound for a common field as needed
for e.g. longer sums and products, linear algebra.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers

open Polynomial IntermediateField Polytime

/-- Rank of z among its conjugates (real part first). -/
def rootIndex (z : ℂ) : ℕ := Set.ncard
  {w : ℂ | aeval w (minpoly ℚ z) = 0 ∧ (w.re < z.re ∨ w.re = z.re ∧ w.im < z.im)}

instance repComplex : PRep ℂ :=
  ⟨fun z => Ensure (IsAlgebraic ℚ z) (Get (coeffList (minpoly ℚ z), rootIndex z))⟩

instance repReal : PRep ℝ := ⟨fun r => Get (r : ℂ)⟩

instance repIntermediateVal {k L : Type*} [Field k] [Field L] [Algebra k L] [PRep L]
    (K : IntermediateField k L) : PRep K :=
  ⟨fun x => Get (x : L)⟩

instance repNumberField {L : Type*} [Field L] [CharZero L] [PRep L] :
    PRep (IntermediateField ℚ L) :=
  ⟨fun K => FINDP θ : L, K = ℚ⟮θ⟯⟩

/-- A polynomial bound on the degree of a (finite-degree) field.
Does not require computing the field. -/
def SmallField {L : Type*} [Field L] [CharZero L] (K : IntermediateField ℚ L) : PTask wₚ :=
  Ensure (NumberField K) (Little (Module.finrank ℚ K))

/-- A finite-table presentation over a finite Galois quotient. -/
def galRep (K : IntermediateField ℚ ℂ) {A : Type*} [PRep A]
    (f : GK K → A) : PTask wₚ :=
  FINDP t : qbar × Finset (qbar × A), GalTable K f t.1 t.2

end OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers

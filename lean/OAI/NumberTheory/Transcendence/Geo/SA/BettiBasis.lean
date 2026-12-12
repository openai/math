module

public import OAI.NumberTheory.Transcendence.Lefschetz.HB
public import OAI.NumberTheory.Transcendence.Geo.Betti.CellFrame
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellDefs
public import OAI.NumberTheory.Transcendence.Geo.SA.EffDefs

/-! # A finite format for Betti bases

Rational Betti bases of cells are given by **dual cycles**. In a
scheme frame, the cycles are given via semialgebraic formulas.
See `bettiBasis`.

More precisely:

* A singular simplex in a component has values in the space of complex
  points over the given base point. Describe it by giving a formula in
  real variables testing whether a complex tuple (a proposed name)
  names the simplex value at a simplex parameter. That is, give
  the graph on names. Formula here means disjunctive normal form
  in polynomial sign conditions, **integer** polynomials.
  Correctness only required on simplex parameters.
* Rational chains (using the chain complex of `Geo.Betti.CellFrame`):
  list with rational coefficients.
* To describe a basis, give cycles, one per basis element,
  realizing the dual coordinate functionals via evaluation.

This file is definitions only (independent of the Betti algorithms).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open AlgebraicGeometry Module Betti AGFrame

variable {R : Type} [CommRing R] {s : (Sp R).pt ℂ}

namespace BasisFormat


/-- Variables for the formula: simplex coordinates, and
real and imaginary parts of the name coordinates. -/
abbrev FormulaVar (q : ℕ) (X : SchFT R) [AGFrame X] :=
  (Σ _ : Fin (q+1), Unit) ⊕ (Σ _ : Vars X, Unit ⊕ Unit)

def coords {q : ℕ} {X : SchFT R} [AGFrame X]
    (t : simplex q) (a : Vars X → ℂ) : FormulaVar q X → ℝ :=
  Sum.elim (fun i => t.val i.1)
    (fun i => Sum.elim (fun _ => (a i.1).re) (fun _ => (a i.1).im) i.2)

/-- A singular simplex by its graph on names, in semialgebraic equations. -/
def simplexFormula {q : ℕ} {X : SchFT R} [AGFrame X]
    (σ : C(simplex q, X.pt s)) : ETask :=
  FIND p : DNF (FormulaVar q X), ∀ t a, p.eval (coords t a) ↔ names a (σ t).val

variable {A : Cell (SchFT R)} [CellRep A] {n : ℤ}

abbrev frame (A : Cell (SchFT R)) (s : (Sp R).pt ℂ) :=
  SS.cellFrame A (singDiagram (SFT.anFunctor s))

/-- The data for one generator: index, degree, simplex. -/
def atom (g : (frame A s).gen n) : ETask :=
  getE g.i ∧ₑ getE g.q ∧ₑ simplexFormula (X := A.X g.i) (s := s) g.s


/-- Rational chain description as a list; repeats allowed. -/
def chain (c : (frame A s).gen n →₀ ℚ) : ETask :=
  SOME l : List ((frame A s).gen n × ℚ),
    ensureE (sparseSum l = c) (
      getE l.length ∧ₑ
      (INPUT k, atom (l.get k).1 ∧ₑ getE (l.get k).2))

/-- Cycle pairing as a linear functional
(to be used only on cycles). -/
def functional (c : (frame A s).gen n →₀ ℚ) : A.HB s ℚ n →ₗ[ℚ] ℚ :=
  ((frame A s).evalH ℚ (add_neg_cancel n)).flip
    ((frame A s).cycleClass (add_neg_cancel n) c)

/-- A coordinate in Betti cohomology, given by a cycle. -/
def coordinate (f : A.HB s ℚ n →ₗ[ℚ] ℚ) : ETask :=
  SOME c, ensureE ((frame A s).IsCycle c ∧ functional c = f) (chain c)

end BasisFormat

/-- A Betti basis by dual cycles. This describes the basis itself;
the scheme cell data, degree, base point and finite index type data
(e.g. size) should be supplied separately. -/
def bettiBasis {A : Cell (SchFT R)} [CellRep A] {n : ℤ} {ι : Type} [ERep ι]
    (b : Basis ι ℚ (A.HB s ℚ n)) : ETask :=
  INPUT i, BasisFormat.coordinate (b.coord i)

end OAI.NumberTheory.Transcendence.Effective

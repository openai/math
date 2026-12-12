module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.DerivedPeriods

/-!
# Descent: statements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic

open Matrix MvPolynomial Groups

variable {p : ℕ} [Fact p.Prime] {m n : Type}

/-- Vanishing ideal over the algebraic numbers of a p-adic tuple. -/
def relations (i : qbar →+* PadicAlgCl p) (x : n → PadicAlgCl p) :
    Set (MvPolynomial n qbar) :=
  {f | eval₂Hom i x f = 0}

def zeros {k K : Type} [Field k] [Field K] (i : k →+* K)
    (S : Set (MvPolynomial n k)) : Set (n → K) :=
  {x | ∀ f ∈ S, eval₂Hom i x f = 0}

/-- The locus (complex points). -/
def loc (i : qbar →+* PadicAlgCl p) (x : n → PadicAlgCl p) : Set (n → ℂ) :=
  zeros (algebraMap qbar ℂ) (relations i x)

/-- Hodge-defined locus: inverse image over the complex numbers defined
over ℚ in the Betti coordinates. -/
def HodgeLocus [DecidableEq n] [Fintype n] (i : qbar →+* PadicAlgCl p)
    (P : GL n ℂ) (x : n → PadicAlgCl p) : Prop :=
  ∃ S : Set (MvPolynomial n ℚ), P.val.mulVec ⁻¹' loc i x = zeros (algebraMap ℚ ℂ) S

/-- Constructible relations by finite unions of closed minus closed. -/
abbrev Condition (n k : Type) [Field k] :=
  List (Set (MvPolynomial n k) × Set (MvPolynomial n k))

def solutions {k K : Type} [Field k] [Field K] (i : k →+* K) (R : Condition n k) :
    Set (n → K) :=
  {x | ∃ s ∈ R, x ∈ zeros i s.1 ∧ x ∉ zeros i s.2}

def HodgeDefined [DecidableEq n] [Fintype n] (P : GL n ℂ) (R : Condition n qbar) : Prop :=
  ∃ B : Condition n ℚ,
    P.val.mulVec ⁻¹' solutions (algebraMap qbar ℂ) R = solutions (algebraMap ℚ ℂ) B

/-- Derived periods in the literal sense of §2: starting from a tuple of
horizontal generators (combined into one), uniquely determine an output by
a Hodge-defined constructible relation. -/
def DerivedBy [DecidableEq n] [Fintype n]
    (V : PackPred) (i : qbar →+* PadicAlgCl p)
    (P : GL n ℂ) (y : n → PadicAlgCl p) : Prop :=
  ∃ (m : Type) (_ : DecidableEq m) (_ : Fintype m)
    (A : Pack m) (x : m → PadicAlgCl p) (R : Condition (m ⊕ n) qbar),
      V A ∧ IsGen i A x ∧ HodgeDefined (glSum (A (algebraMap qbar ℂ) 1, P)) R ∧
        ∀ z, Sum.elim x z ∈ solutions i R ↔ z = y

/-- The conclusions of the descent theorem and its derived-period corollary,
for a given class of input packs and one embedding.

Output comparisons may be completely arbitrary! Applying this at geometric
output comparisons, the meaning of Hodge-defined is just as in the paper,
and in particular the `DerivedBy` characterization is with *only* the input
and output spaces (no auxiliary comparisons of unclear provenance).

Even the iteration/joint claims are immediate once we have this statement:
`Derived` is closed under taking tuples, projection, and rational Hodge maps
(read also as closure under suitable unique outputs).
-/
structure Descent (V : PackPred) (i : qbar →+* PadicAlgCl p) : Prop where
  locus ⦃n : Type⦄ [DecidableEq n] [Fintype n] (A : Pack n) (x : n → PadicAlgCl p) :
    V A → IsGen i A x → HodgeLocus i (A (algebraMap qbar ℂ) 1) x
  derived ⦃n : Type⦄ [DecidableEq n] [Fintype n] (P : GL n ℂ) (x : n → PadicAlgCl p) :
    Derived V i P x →
      HodgeLocus i P x ∧ (∀ j, x j ∈ fieldAt V p) ∧ LinearDesc i P x
  iff_derived ⦃n : Type⦄ [DecidableEq n] [Fintype n] (P : GL n ℂ) (x : n → PadicAlgCl p) :
    Derived V i P x ↔ DerivedBy V i P x

  pair ⦃m n : Type⦄ [DecidableEq m] [DecidableEq n] [Fintype m] [Fintype n]
      (P : GL m ℂ) (Q : GL n ℂ) (x : m → PadicAlgCl p) (y : n → PadicAlgCl p) :
    Derived V i (glSum (P, Q)) (Sum.elim x y) ↔
      Derived V i P x ∧ Derived V i Q y
  unique ⦃m n : Type⦄ [DecidableEq m] [DecidableEq n] [Fintype m] [Fintype n]
      (P : GL m ℂ) (Q : GL n ℂ) (x : m → PadicAlgCl p) (y : n → PadicAlgCl p)
      (R : Condition (m ⊕ n) qbar) :
    HodgeDefined (glSum (P, Q)) R →
    (∀ z, Sum.elim x z ∈ solutions i R ↔ z = y) →
    Derived V i P x →
      Derived V i Q y ∧
      ∀ j, y j ∈ IntermediateField.adjoin ℚ (Set.range i ∪ Set.range x)

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic

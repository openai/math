module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Defs
public import OAI.NumberTheory.Transcendence.Eff.ExternalDefs
public import Mathlib.Computability.Partrec
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Statement of the period relation ideal algorithm

Paper 1, `thm:A` (first paragraph). Integer-coded, uniform, total computability.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.KZ.Relations

attribute [local instance 2000] Effective.realCharZero Effective.algebraicFieldSubsemiring
  Effective.realAlgebraicFieldSubsemiring

open Effective
open scoped Classical

abbrev RealCode := ℕ ×
    List (List (PolyCode AlgCode × Bool)) × PolyCode AlgCode × PolyCode AlgCode

def decodeReal (p : RealCode) : Presentation p.1 where
  region := p.2.1.map fun clause =>
    clause.map fun t => (decodePoly decodeAlg p.1 t.1, t.2)
  numerator := decodePoly decodeAlg p.1 p.2.2.1
  denominator := decodePoly decodeAlg p.1 p.2.2.2

abbrev PeriodCode := RealCode × RealCode

def period (p : PeriodCode) : Option ℂ :=
  if (decodeReal p.1).Valid ∧ (decodeReal p.2).Valid then
    some ⟨(decodeReal p.1).value, (decodeReal p.2).value⟩ else none

/-- None for relations over qbar; otherwise, over the specified number field. -/
abbrev BaseCode := Option (List ComplexCode)

def base : BaseCode → IntermediateField ℚ ℂ
  | none => qbar
  | some l =>
    IntermediateField.adjoin ℚ
      ((Subtype.val : qbar → ℂ) '' {x | x ∈ l.map decodeComplex})

/-- Field expressions in the input tuple, in postfix notation:

* Tokens 0..5 denote 0, 1, +, -, *, / respectively.
* Token i+6 denotes variable i (zero-based). -/
abbrev Expr := List ℕ

def step {K : Type*} [Field K] (x s : List K) : ℕ → Option (List K)
  | 0 => some (0 :: s)
  | 1 => some (1 :: s)
  | 2 => match s with
    | b :: a :: t => some ((a + b) :: t)
    | _ => none
  | 3 => match s with
    | b :: a :: t => some ((a - b) :: t)
    | _ => none
  | 4 => match s with
    | b :: a :: t => some ((a * b) :: t)
    | _ => none
  | 5 => match s with
    | b :: a :: t => if b = 0 then none else some ((a / b) :: t)
    | _ => none
  | i + 6 => x[i]?.map (· :: s)

def eval {K : Type*} [Field K] (x : List K) (e : Expr) : Option K :=
  match e.foldlM (step x) [] with
  | some [z] => some z
  | _ => none

/-- Output: a finite list of generators and two decision bits. -/
abbrev Answer := List (PolyCode ComplexCode) × Bool × Bool

def decodeIn (K : IntermediateField ℚ ℂ) (z : ComplexCode) : K :=
  if h : (decodeComplex z : ℂ) ∈ K then ⟨_, h⟩ else 0

open MvPolynomial in
def Correct (K : IntermediateField ℚ ℂ) (x : List ℂ) (a : Answer) : Prop :=
  (∀ p ∈ a.1, ∀ t ∈ p, (decodeComplex t.2 : ℂ) ∈ K) ∧
  Ideal.span {p : MvPolynomial (Fin x.length) K | p ∈ a.1.map (decodePoly (decodeIn K) x.length)} =
    RingHom.ker (aeval x.get) ∧
  (a.2.1 = true ↔ Function.Injective x.get) ∧
  (a.2.2 = true ↔ AlgebraicIndependent K x.get)

/-- A general relation algorithm on some class of numbers, parameterized by how to input them.

For the ideal of relations of the tuple itself, simply take as expressions
the variables. The interface also gives a test for definedness (invoke
separately on each expression to know individual definedness), a test for
algebraic independence, and pairwise distinctness (so, in particular,
a test for equality by using a list of two expressions).
-/
def Algorithm {α : Type} [Primcodable α] (decode : α → Option ℂ) : Prop :=
  ∃ f : BaseCode × List α × List Expr → Option Answer, Computable f ∧
    ∀ b xs es,
      match (xs.mapM decode).bind fun x => es.mapM (eval x) with
      | none => f (b, xs, es) = none
      | some y => ∃ a, f (b, xs, es) = some a ∧ Correct (base b) y a

set_option synthInstance.maxSize 500 in
/-- Computing all period relations. -/
def PeriodAlgorithm : Prop := Algorithm period

/-- Representation coverage. -/
def Coverage : Prop :=
  Function.Surjective decodeAlg ∧ Function.Surjective decodeComplex ∧
  (∀ (K : IntermediateField ℚ ℂ),
    letI : Algebra ℚ K := Subalgebra.algebra K.toSubalgebra
    letI : Module ℚ K := Algebra.toModule
    FiniteDimensional ℚ K ↔ ∃ l, base (some l) = K) ∧
  Function.Surjective (fun p : RealCode => (⟨p.1, decodeReal p⟩ : Σ n, Presentation n)) ∧
  (∀ z, z ∈ periodRing ↔ ∃ p, period p = some z)

end OAI.NumberTheory.Transcendence.KZ.Relations

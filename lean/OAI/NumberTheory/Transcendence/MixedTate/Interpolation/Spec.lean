module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Arithmetic interpolation for path generators: statement

An auxiliary theorem for paper 2. It licenses turning polynomial tests on
Kummer labels / continuous archimedean outputs of a Steinberg pair of a
number field into polynomial tests at freely varying inputs (in a particular
degree range).

Related source: OpenAI, "Classical polylogarithms, zeta values, and depth over
global fields". Our statement and proof are tailored to the path application.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Interpolation

open NumberField
open scoped ComplexConjugate

/-- Polynomiality of bounded degree, by line testing. No finiteness, continuity
or finite-rank assumption is imposed. -/
def DegreeLE {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (d : ℕ) (f : V → W) : Prop :=
  ∀ a b : V, ∃ c : ℕ → W, ∀ t : ℂ, f (a + t • b) =
    ∑ i ∈ Finset.range (d+1), t^i • c i

/-- Archimedean algebra, for totally imaginary fields. -/
abbrev Arch (F : Type*) [Field F] := InfinitePlace F → ℂ

def realize {F : Type*} [Field F] : F →+* Arch F :=
  RingHom.pi InfinitePlace.embedding

abbrev GridIdx (F : Type*) [Field F] (J : Type*) :=
  (Bool × Bool × InfinitePlace F) ⊕ J

/-- Log and continuous outputs. Booleans: `true` for complement,
respectively `true` for conjugation. -/
def grid {F : Type*} [Field F] {J : Type*}
    (f : Arch F → J → ℂ) (z : Arch F) : GridIdx F J → ℂ
  | .inl (b, c, w) =>
    let t := Complex.log (if b then 1 - z w else z w)
    if c then conj t else t
  | .inr j => f z j

/-- Arithmetic interpolation: testing polynomial functionals of degree ≤1
in the second Kummer label, with continuous archimedean outputs. -/
def ArithmeticInterpolation : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    {J : Type} [Finite J]
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (x : Additive Fˣ →+ V) (_ : Submodule.span ℂ (Set.range x) = ⊤)
    (O : Set (Arch F)) (_ : IsOpen O)
    (_ : ∀ z ∈ O, ∀ w, z w ≠ 0 ∧ z w ≠ 1)
    (f : Arch F → J → ℂ) (_ : ContinuousOn f O)
    (_ : AlgebraicIndependent ℂ (fun i (z : O) => grid f z.val i))
    (d : ℕ) (p : (V × V) × (J → ℂ) → ℂ) (_ : DegreeLE d p)
    (_ : ∀ a r, DegreeLE 1 (fun b => p ((a, b), r)))
    (_ : ∀ a b : Fˣ, (a : F) + b = 1 → realize (a : F) ∈ O →
      p ((x (.ofMul a), x (.ofMul b)), f (realize (a : F))) = 0),
    ∀ t, p t = 0


end OAI.NumberTheory.Transcendence.MixedTate.Interpolation

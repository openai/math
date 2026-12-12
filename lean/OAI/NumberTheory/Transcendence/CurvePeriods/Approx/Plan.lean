module

public import Mathlib.RingTheory.Norm.Defs
public import OAI.NumberTheory.Transcendence.CurvePeriods.Approx.Defs
public import OAI.NumberTheory.Transcendence.CurvePeriods.Count.Defs
public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Local

/-!
# Approximation and counting: generic interfaces

We first state the results over arbitrary fields satisfying
a suitable subspace property.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

namespace Approx

def ArchProperty {K : Type} [NormedField K] [CharZero K]
    (E : IntermediateField ℚ K) : Prop :=
  IntegerProduct ∅ E (fun p ↦ (⊥ : IntermediateField ℚ (Count.Local p)))

def RankCore : Prop := ∀ E, ArchProperty E → RankLaw E

def ListsCore : Prop := ∀ E, RankLaw E → ListLaw E

def RealCore : Prop := ∀ E, ListLaw E → RealLaw E

def RealAlgebraicCore : Prop :=
  ∀ E, ListLaw E → (∀ x : ℝ, IsAlgebraic ℚ x → x ∈ E) → RealAlgebraicLaw

def MVCore : Prop := ∀ E, ListLaw E → MVLaw E

def ComplexCore : Prop :=
  ∀ E D, ArchProperty E → RankLaw E → (∀ z ∈ D, z.re ∈ E ∧ z.im ∈ E) → ComplexLaw D

def FormCore : Prop := ∀ E, ArchProperty E → FormLaw E

def ExtensionCore : Prop := ∀ E, FormLaw E → ExtensionLaw E

def ComplexMVCore : Prop := ∀ E, ExtensionLaw E → ComplexMVLaw E

end Approx

namespace Count

open Approx Polynomial Filter
open scoped IntermediateField

/-- Both forms of the counting theorem (at the given fields). -/
structure Law (S : Finset Nat.Primes) (E : IntermediateField ℚ ℝ)
    (Ep : ∀ p : S, IntermediateField ℚ (Local p)) : Prop where
  count (F : Family) (T : System S) (hf : T.InFields E Ep)
    (h : T.Independent F) : T.Conclusion F
  general (F : Family) (T : System S) (hf : T.InFields E Ep)
    (h : T.General F) : T.Conclusion F

/-- Counting theorem using the integer form of the joint property. -/
def IntegerCount : Prop := ∀ S E Ep, IntegerProduct S E Ep → Law S E Ep

def IntegerCountCore : Prop :=
  ∀ S E Ep, IntegerProduct S E Ep →
    ∀ (F : Family) (T : System S), T.InFields E Ep → T.General F → T.Conclusion F

/-- Identification of D. -/
def DLeast : Prop :=
  ∀ {K : Type} [NormedField K] (f : ℤ[X]) (ξ : K),
    IsLeast (insert 1 {z | ∃ x : K, aeval x f = 0 ∧ z = dist ξ x}) (D f ξ)

/-! ## Approximation by real algebraic numbers -/

/-- Totally real and full symmetric group on the conjugates.
We formulate using the primitive version of the minimal polynomial;
see `primitiveMinpoly_spec`. -/
def strong (a : ℝ) : Prop :=
  ((primitiveMinpoly a).map (algebraMap ℤ ℝ)).Splits ∧ symmetric (primitiveMinpoly a)

/-- All nearest laws from exact-degree strong approximation
through ordinary approximation of bounded degree, in a given class R. -/
structure AllNearest (ξ : ℝ) (d : ℕ) (R : Set ℝ) (w : ℝ) : Prop where
  strong : Nearest ξ (exactDegree ℝ d ∩ R ∩ {a | strong a}) w
  exact : Nearest ξ (exactDegree ℝ d ∩ R) w
  bounded : Nearest ξ (boundedDegree ℝ d ∩ R) w
  any (S : Set ℝ) (lo : exactDegree ℝ d ∩ R ∩ {a | Count.strong a} ⊆ S)
    (hi : S ⊆ boundedDegree ℝ d ∩ R) : Nearest ξ S w

/-- Nearest real algebraic numbers. Norm from ℚ(a) to ℚ. -/
structure NearestLaw (E : IntermediateField ℚ ℝ) : Prop where
  basic (ξ : ℝ) (h : ξ ∈ E) (ht : Transcendental ℚ ξ) (d : ℕ) (hd : 1 ≤ d) :
    AllNearest ξ d Set.univ d
  koksma (ξ : ℝ) (h : ξ ∈ E) (ht : Transcendental ℚ ξ) (d : ℕ) (hd : 1 ≤ d) :
    Nearest ξ (boundedDegree ℝ d) d
  integers (ξ : ℝ) (h : ξ ∈ E) (ht : Transcendental ℚ ξ) (d : ℕ) (hd : 2 ≤ d) :
    AllNearest ξ d {a | IsIntegral ℤ a} ((d : ℝ) - 1)
  prescribed (ξ : ℝ) (h : ξ ∈ E) (ht : Transcendental ℚ ξ)
      (d : ℕ) (hd : 3 ≤ d) (N : ℤ) (hN : N ≠ 0) :
    AllNearest ξ d {a | IsIntegral ℤ a ∧
      Algebra.norm ℚ (IntermediateField.AdjoinSimple.gen ℚ a) = N} ((d : ℝ) - 2)

def NearestCore : Prop := ∀ E, Law ∅ E (fun _ ↦ ⊥) → NearestLaw E

/-! ## Monic cubic count -/

namespace Cubic

def within (strict : Bool) (p : ℤ[X]) (x r : ℝ) : Prop :=
  ∃ a : ℝ, aeval a p = 0 ∧ (if strict then dist x a < r else dist x a ≤ r)

/-- The cubics to be counted. -/
def cubics (x y : ℝ) (strict : Bool) (a b H : ℝ) : Set ℤ[X] :=
  {p | p.natDegree = 3 ∧ p.Monic ∧ Irreducible p ∧ p.supNorm ≤ H ∧
    (p.rootSet ℝ).ncard = 3 ∧ symmetric p ∧
    within strict p x (H ^ (-a)) ∧ within strict p y (H ^ (-b))}

def factor (x y : ℝ) : ℝ :=
  8 * |x-y| / (3 * ((X - C x) * (X - C y)).supNorm ^ 3)

structure Conclusion (x y : ℝ) : Prop where
  pos : 0 < factor x y
  finite (strict : Bool) (a b H : ℝ) : (cubics x y strict a b H).Finite
  small (strict : Bool) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hs : a + b < 3) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H : ℝ in atTop, ∃ e : ℝ, |e| ≤ H ^ (-δ) ∧
      ((cubics x y strict a b H).ncard : ℝ) = factor x y * H ^ (3-a-b) * (1 + e)
  large (strict : Bool) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hl : 3 < a + b) :
    ∀ᶠ H in atTop, cubics x y strict a b H = ∅

end Cubic

def CubicCore : Prop :=
  ∀ E, Law ∅ E (fun _ ↦ ⊥) →
    ∀ x y : ℝ, x ∈ E → y ∈ E → AlgebraicIndependent ℚ ![x,y] → Cubic.Conclusion x y

end Count

end OAI.NumberTheory.Transcendence.CurvePeriods

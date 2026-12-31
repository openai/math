module

public import OAI.NumberTheory.Langlands.Tensor.TensorChange
public import OAI.NumberTheory.Langlands.Tensor.Restricts
public import OAI.NumberTheory.Langlands.Tensor.Test.Relabel
public import OAI.NumberTheory.Langlands.Tensor.Semiring

/-!
# Abstract preorders for spectral comparison

For instance, ordinary restriction, and variants such as blocked comparison.
We isolate axioms of compatibility with tensor operations.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

/-- A relation on tests for every finite nonempty set of labels.
Convention: smaller test first (e.g., restriction from right to left). -/
abbrev Comparisons (K : Type) [Field K] :=
  ∀ ⦃X : Type⦄ [Finite X] [Nonempty X], Test X K → Test X K → Prop

variable {K X Y : Type} [Field K]

def Ordinary : Comparisons K :=
  fun {_} _ _ x y => Test.Restricts .trivial y x

namespace Comparisons

/-- Rules for constructing points and doing spectral comparisons. -/
structure Rules (R : Comparisons K) : Prop where
  of_restricts : ∀ {X} [Finite X] [Nonempty X] {x y : Test X K},
    Test.Restricts .trivial y x → R x y
  trans : ∀ {X} [Finite X] [Nonempty X] {x y z : Test X K},
    R x y → R y z → R x z
  add : ∀ {X} [Finite X] [Nonempty X] {x y : Test X K},
    R x y → ∀ z, R (x + z) (y + z)
  mul : ∀ {X} [Finite X] [Nonempty X] {x y : Test X K},
    R x y → ∀ z, R (x * z) (y * z)
  relabel : ∀ {X Y} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {x y : Test X K}, R x y → ∀ (f : X → Y), R (Test.relabel f x) (Test.relabel f y)

/-- Allow eliminating extra sites in a comparison by simulating
all ordinary restrictions back to the original sites, on all powers.
Used for extension of modular points by a midpoint. -/
def Simulation (R : Comparisons K) : Prop :=
  ∀ {X Y} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (f : X → Y), Function.Injective f →
    ∀ {x : Test X K} {y : Test Y K}, R (Test.relabel f x) y →
      ∀ {z : Test X K},
        (∀ (n : ℕ) (w : Test X K),
          Test.Restricts .trivial (y ^ n) (Test.relabel f w) →
          Test.Restricts .trivial (z ^ n) w) →
        R x z

/-- Stability under asymptotic comparison.
The 'for every ε' hypothesis found by spectral comparison. -/
def Saturated (R : Comparisons K) : Prop :=
  ∀ {X} [Finite X] [Nonempty X] {x y : Test X K}, y ≠ 0 →
    (∀ ε : ℝ, 0 < ε → ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ Real.log m ≤ n * ε ∧
      R (x ^ n) ((m : Test X K) * y ^ n)) → R x y

end Comparisons

theorem Price.along_test (p : Price Y K) (f : X → Y) (x : Test X K) :
    p.along f x = p (Test.relabel f x) := by
  induction x using Test.ind
  rw [Test.relabel_mk]
  exact p.along_eval ..

namespace Price

/-- Respects comparisons on all finite lists; think modularity. -/
def Respects (p : Price X K) (R : Comparisons K) : Prop :=
  ∀ ⦃Y⦄ [Finite Y] [Nonempty Y] (f : Y → X) ⦃x y : Test Y K⦄,
    R x y → p.along f x ≤ p.along f y

variable {R : Comparisons K} {p : Price X K}

theorem Respects.along (h : p.Respects R) (f : Y → X) :
    (p.along f).Respects R := by
  intro Z _ _ g x y hxy
  specialize h (f ∘ g) hxy
  simp only [along_test, Test.relabel_relabel] at *
  exact h

variable [Finite X] [Nonempty X]

theorem Respects.le (h : p.Respects R) {x y : Test X K} (hxy : R x y) : p x ≤ p y := by
  simpa only [along_test, Test.relabel_id] using h id hxy

theorem respects_iff (hR : R.Rules) :
    p.Respects R ↔ ∀ ⦃x y : Test X K⦄, R x y → p x ≤ p y := by
  refine ⟨fun h _ _ => h.le, fun h => ?_⟩
  intro Y _ _ f x y hxy
  rw [along_test, along_test]
  exact h (hR.relabel hxy f)

end Price
end OAI.NumberTheory.Langlands.Tensor

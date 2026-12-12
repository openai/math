module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Order.Filter.Curry

/-! # Interpolation columns for ME
In papers 3 and 4 we need the multiplicative (binomial) exclusions of
“Multiplicative independence of e and π via elliptic interpolation”
(ME). This file specifies shared ingredients of that argument: columns
made out of Eisenstein series, periods, and (jets of) exponentials.

We work at modular weight `12*k`, clearing poles compared with ME.
In a cusp chart we evaluate the columns on
* q in the unit disk;
* a pair X,Y of complex numbers, corresponding to frame coordinates;
* additionally, the exponential variable, via the test coefficients below.

No period geometry needed for these definitions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME

/-- Fourier coefficients of E₂, E₄, E₆, parameterized by power and multiplier. -/
def eisCoeff (p : ℕ) (c : ℤ) (n : ℕ) : ℤ :=
  if n = 0 then 1 else c * ArithmeticFunction.sigma p n

def eis (p : ℕ) (c : ℤ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, eisCoeff p c n * q ^ n

abbrev eq2 := eis 1 (-24)
abbrev eq4 := eis 3 240
abbrev eq6 := eis 5 (-504)

/-- Column indices: fibre degree index, second-coordinate exponent
index, modular power index. There are `d*d*k` such columns. -/
abbrev Col (k d : ℕ) := Fin d × Fin d × Fin k

section

variable {k d L : ℕ}

/-- Total degree after including the exponential factor. -/
def total (d : ℕ) := 8 * d

def fiberDegree (i : Fin d) := 4 * (d + i.val)
def frequency (i : Fin d) := total d - fiberDegree i

lemma fiber_degree_add (i : Fin d) :
    fiberDegree i + frequency i = total d := by
  unfold frequency total fiberDegree
  omega

lemma frequency_injective : Function.Injective (frequency (d := d)) := by
  intro i j h
  have hi := fiber_degree_add i
  have hj := fiber_degree_add j
  unfold fiberDegree at hi hj
  exact Fin.ext (by omega)

namespace Col

variable (c : Col k d)

def e := 2 * c.2.1.val
def x := fiberDegree c.1 - c.e
def a := 2 * c.2.2.val
def b := 3 * (k - c.2.2.val) + (d + c.1.val - c.2.1.val)

lemma fiber_degree : c.x + c.e = fiberDegree c.1 := by
  unfold x e fiberDegree
  omega

/-- Modular weight equation. -/
lemma weight : 4 * c.b + 6 * c.a + c.e = 12 * k + c.x := by
  have := c.fiber_degree
  unfold fiberDegree e at this
  unfold b a e
  omega

/-- The column before including the exponential-polynomial factor. -/
def val {R : Type*} [CommSemiring R] (E4 E6 X B : R) : R :=
  E4 ^ c.b * E6 ^ c.a * X ^ c.x * B ^ c.e

def cusp (q X Y : ℂ) : ℂ :=
  c.val (eq4 q) (eq6 q) X (eq2 q * X + 12 * Y)

end Col

/-- `r`-th derivative at zero of `t^i exp(nt)`. -/
def jet (r n i : ℕ) : ℕ :=
  r.descFactorial i * n ^ (r - i)

/-- Coefficients specifying an auxiliary function. -/
abbrev ArrayCoeff (k d L : ℕ) := (Col k d × Fin L) → ℤ

namespace ArrayCoeff

/-- Coefficients in the test corresponding to derivative index `r`. -/
def test (P : ArrayCoeff k d L) (r : ℕ) (c : Col k d) : ℤ :=
  ∑ i : Fin L, P (c, i) * (jet r (frequency c.1) i.val : ℤ)

def testCusp (P : ArrayCoeff k d L) (r : ℕ) (q X Y : ℂ) : ℂ :=
  ∑ c : Col k d, (P.test r c : ℂ) * c.cusp q X Y

end ArrayCoeff

end

open Filter

/-! Parameters with iterated limits. The depth and fibre degree
depend on the first, slow, parameter; weight and length on the second. -/

abbrev Param := ℕ × ℕ
abbrev large : Filter Param := atTop.curry atTop

namespace Param

variable (p : Param)

def depth : ℕ := p.1 ^ 40
def d : ℕ := p.1 ^ 53

def L : ℕ := 2 ^ p.2
def k : ℕ := p.2 * p.L

/-- Number of endpoint tests. -/
def tests : ℕ := p.depth * p.L

abbrev ArrayCoeff := ME.ArrayCoeff p.k p.d p.L

/-- Nonzero certificate, tests small throughout a deep cusp chart. -/
structure Deep (c V : ℝ) (θ : ℂ) (P : p.ArrayCoeff) : Prop where
  nz : P ≠ 0
  coefficients (r : ℕ) (hr : r < p.tests) (j : Col p.k p.d) :
    |(P.test r j : ℝ)| ≤ Real.exp ((p.1 : ℝ) ^ 2 * p.k)
  small (r : ℕ) (hr : r < p.tests) (q X : ℂ)
    (hq : ‖q‖ ≤ Real.exp (-c * p.depth)) (hX : ‖X‖ ≤ V) :
    ‖P.testCusp r q X θ‖ ≤ Real.exp (-((p.1 : ℝ) ^ 43 * p.k))

end Param

/-- Propagation objective. For a target ratio θ, no nonzero certificate
can have all of its tests small even on this restricted chart. -/
def Obstruction (θ : ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ V : ℕ → ℝ,
    ∀ᶠ p : Param in large, ∀ P : p.ArrayCoeff, ¬ p.Deep c (V p.1) θ P

end OAI.NumberTheory.Transcendence.Exponential.ME

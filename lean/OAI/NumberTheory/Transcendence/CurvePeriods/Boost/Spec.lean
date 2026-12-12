module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Key
public import OAI.NumberTheory.Transcendence.CurvePeriods.RootI
public import OAI.NumberTheory.Transcendence.CurvePeriods.Core.Pump
public import OAI.NumberTheory.Transcendence.CurvePeriods.Core.Pace
public import OAI.NumberTheory.Transcendence.CurvePeriods.Boost.Approx
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.CoeffsSubring
public import OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPower

/-!
# Booster interface

One-step arithmetic amplification for the Key Lemma of paper 6. This
replaces the Boost Lemma (lem:boost) with a dual transfer of *nonvanishing*
against a small integral probe.

We use probes on tensor powers and their coefficients in directions,
`splitDot f j A E`. Counting the number of "bad seeds" in the Boost Lemma is
replaced by keeping track of the order `j`. The conclusion of an amplification
step is a *single* descendant retaining nonvanishing, with the same
(unselected exponents and block-)grade, biased distribution, and controlled
order increase. There is no branching count or real error term.

An input for this form of boosting is the bridge deformation property
of the tensors; it is abstracted as the hypothesis `hdeform` below.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open NumberField OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K] {i : RootI K}
  {n : Type} [Fintype n] [DecidableEq n]
  {cmp : Comparison K n} {S : Marks K}

/-- A low view uses the given archimedean place of the distinguished
copy of `K`, and may label any marked weight system. -/
def KeyData.views (D : KeyData i cmp S) (σ : qbar →+* ℂ)
    (t : InfinitePlace K × S) : Prop :=
  RootI.Good σ ∧ t.1 = i.move D.star σ

namespace Boost

open Filter MvPolynomial Pace OAI.NumberTheory.Transcendence.Tensor.Dual
open Real (exp)
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {L : ℕ}

/-- Budget for input heights (logarithmic, per copy). -/
def budget (p : Pace L) : ℝ := (L : ℝ)^100 * p.light

def height (p : Pace L) : ℝ := lam L ^ 3 * p.N

def precision (p : Pace L) : ℝ := (m L : ℝ)^10 * p.N

structure SmallProbe (p : Pace L) {I : Type} [Fintype I] {k : ℕ}
    (f : (Fin k → I) → ℤ) : Prop where
  pos : 0 < k
  card : (Fintype.card I : ℝ) ≤ exp (budget p)
  bound w : |(f w : ℝ)| ≤ exp (budget p * k)

/-- Small polynomial parametrization over ℤ. -/
structure SmallFamily (p : Pace L) {I Param : Type}
    (A : I → MvPolynomial Param (MvPolynomial (Vars L) ℂ)) : Prop where
  norm z : ‖A z‖ ≤ exp (budget p)
  integer z : A z ∈ coeffsSubring _ (coeffsSubring _ ⊥)

/-- One-step dual boosting property. -/
structure Works (D : KeyData i cmp S) (hi lo : ℕ) (p : Pace L) : Prop where
  boost (e : n ↪ Lane L)
    {I : Type} [Fintype I] {k : ℕ} {f : (Fin k → I) → ℤ}
    (hf : SmallProbe p f)
    {Param : Type} {A E : I → MvPolynomial Param (MvPolynomial (Vars L) ℂ)}
    (hA : SmallFamily p A) (hE : SmallFamily p E)
    (model : InfinitePlace K × S → (I → MvPolynomial (Vars L) ℂ) → Prop)
    (hdeform : ∀ q : Param → qbar, (∀ a, IsOfFinOrder (q a)) →
      Deform D.views model (height p) (precision p)
        (fun z => pump e (fun _ => D.High hi) (eval (fun a => C (q a : ℂ)) (A z))))
    {j : ℕ} {β : Vars L →₀ ℕ}
    (hmin : lam L ^ 2 * k * p.N ≤ blockMass e p.w β)
    (hmax : ∑ l, laneMass p.w β l ≤ (m L : ℝ)^2 * k * p.N)
    (hne : ∃ a, coeff β (coeff a (splitDot f j A E)) ≠ 0) :
    ∃ t X E' j' β',
      model t (fun z => pump e (fun _ => D.Low lo t) (X z)) ∧
      coeff β' (splitDot f j' X E') ≠ 0 ∧
      (j' : ℝ) ≤ j + k / (m L : ℝ) ∧
      SameGrade e β β' ∧
      charge e p.w (D.wt t.2) β' ≤ D.κ / 2 * blockMass e p.w β

class Results : Prop where
  works {K : Type} [Field K] [NumberField K] {i : RootI K}
    {n : Type} [Fintype n] [DecidableEq n]
    {cmp : Comparison K n} {S : Marks K}
    (D : KeyData i cmp S) {hi lo : ℕ} (hhi : 0 < hi) (hlo : 0 < lo) :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L,
      (∀ j, ∃ X, D.Sample (p.w j) X) → Works D hi lo p

end Boost

end OAI.NumberTheory.Transcendence.CurvePeriods

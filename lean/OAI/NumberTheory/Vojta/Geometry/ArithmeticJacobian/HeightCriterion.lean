module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Basic

/-!
# Arithmetic Jacobian estimate in bounded degree

The milestone `BoundedDegreeJacobianBound` is stated in terms of function fields; this allows its
proof, using a valuation-wise limit (variant) and a tensor norm over conjugates
(as in [CV]), to be developed independently of the scheme layer.

* The values `J` are logarithmic Jacobians relative to one reference
  determinant.  At a place, choose any one among a fixed finite list of
  these logarithmic Jacobians. We bound the weighted sum of logarithms.
* For the chosen chart only, a penalty is charged if one of the coordinate
  functions is not a unit at a finite place. Regardless of how many
  coordinates are nonunits, the cost is one step `log p / e`, so the cost
  times the local weight is log norm divided by field degree.
* Evaluation on specializing `K` is expressed by `IsEval`, equivalently
  evaluation into the ultraproduct field together with choices of
  representatives. Thus any fixed finite list of nonzero elements of `K`
  eventually specializes to nonzero elements.
* The scale `H` tends to infinity. The fields are allowed to change,
  of bounded degree. The discriminant term has exactly the normalization
  of Theorem A of Main (and `logDiscr`).

This asymptotic Jacobian estimate will be used on a finite system of log
charts to give a proof of Theorem A.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Module Filter OAI.NumberTheory.Transcendence.Arith

structure IsEval {ι K : Type} {F : ι → Type} [Field K] [∀ i, Field (F i)]
    (u : Ultrafilter ι) (eval : K → ∀ i, F i) : Prop where
  zero : ∀ᶠ i in u, eval 0 i = 0
  one : ∀ᶠ i in u, eval 1 i = 1
  add (x y : K) : ∀ᶠ i in u, eval (x + y) i = eval x i + eval y i
  mul (x y : K) : ∀ᶠ i in u, eval (x * y) i = eval x i * eval y i

def step {K : Type} [Field K] [NumberField K] : Place K → ℝ
  | .fin v => Real.log (v.resPrime.val : ℝ) / v.e
  | .inf _ => 0

open scoped Classical in
def penalty {K : Type} [Field K] [NumberField K] {I : Type}
    (v : Place K) (f : I → K) : ℝ :=
  if ∀ i, v.abv (f i) = 1 then 0 else step v

def BoundedDegreeJacobianBound : Prop :=
  ∀ {ι K : Type} {F : ι → Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]
    [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {u : Ultrafilter ι} {eval : K → ∀ i, F i} (_heval : IsEval u eval)
    (_hdeg : ∃ r, ∀ i, Module.finrank ℚ (F i) ≤ r)
    {H : ι → ℝ} (_hlim : Tendsto H u atTop)
    (_hht : ∀ x : K, ∃ C, ∀ᶠ i in u, height (eval x i) ≤ C * H i)
    {I : Type} [Fintype I] [DecidableEq I] (b : Basis I K Ω[K⁄ℚ])
    {A : Type} [Fintype A] [Nonempty A]
    (f : A → I → K) (_hf : ∀ a j, f a j ≠ 0)
    (J : A → K) (_hJ : ∀ a, J a = b.det (fun j => dlog ℚ (f a j)))
    (_hJ0 : ∀ a, J a ≠ 0)
    {ε : ℝ} (_hε : 0 < ε),
  ∀ᶠ i in u, ∀ sel : Place (F i) → A,
    (∑ᶠ v : Place (F i), v.weight *
      (Real.log (v.abv (eval (J (sel v)) i)) -
        penalty v (fun j => eval (f (sel v) j) i))) ≤
      Real.log |NumberField.discr (F i)| / Module.finrank ℚ (F i) + ε * H i

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

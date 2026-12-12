module

public import OAI.NumberTheory.Vojta.Unbounded.Four.Algorithm.Computability
public import OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.FirstOrderTest
public import OAI.NumberTheory.Vojta.Unbounded.Four.Plane.PlaneCurve
import OAI.NumberTheory.Vojta.Unbounded.Four.Algorithm.GenusAndMarks
import OAI.NumberTheory.Transcendence.ACF.QuantifierElimination
import OAI.NumberTheory.Transcendence.Eff.QE
import OAI.NumberTheory.Transcendence.Effective.AlgebraicNormalization
import OAI.NumberTheory.Transcendence.Geo.SA.EffBaseStep

/-!
# Algorithm computing the exceptional curves for four terms

This module combines the algorithmic steps from the manuscript's
`sec:algorithm`, culminating in a single computability theorem.
Its geometric/arithmetic hypotheses are supplied in proving
Theorem C. For the exact list, see `algorithm` below. In particular,
those inputs include a **computable degree bound** from the proof, but
not computability of any of the height constants.

## Output

Input a rational c > 1, numerator and denominator; output all
exceptional-curve equations (normalized as explained in
`Four.Plane.PlaneCurve`) and the one rational equation
for their union. See `Computability` for codes. This conforms to the stronger
computability proposition (`prop:compute`), in the affine chart
`[1:x:y:-1-x-y]`. Affine rather than homogeneous equations to
keep the normalization and factoring simpler. The required locus
is **off-boundary**, hence in this chart. Nothing is lost even as regards
projective curves: to homogenize these equations one needs only
effective arithmetic of algebraic numbers (collect coefficient sums
to test for zero to find the actual total degree).

## Procedure

Here is how to compute the output, given the degree-bound algorithm.
Let n ≥ 1 be such that 1 + 1/n ≤ c and let d be the resulting
bound. The verifier uses first-order conditions on unknown coefficients
in Qbar as in the manuscript:

* Eligibility of a polynomial: for a given m ≤ d and polynomial p of
  degree m, require `PlaneCurve p`.
  This includes testing for possible factorizations. Since total
  degrees of nonzero polynomials add under products, factors of
  degree ≤ m suffice.
* For each g ∈ {0,1} and r ≤ 4m with c(2g−2+r) ≤ m, apply
  `LowGenus.test g m r p` — the polynomial conditions (witnessing
  a normalization of the right genus with exactly r marks) of
  the manuscript.
  Require the disjunction of these tests as well; this completes
  the eligibility test on p (`criterion`).
* A list is exhaustive and accurate iff every polynomial on the
  list has degree ≤ d and for each m ≤ d and polynomial p of
  degree m, eligibility is equivalent to p being on the list.

As in the manuscript use ACF quantifier elimination. Whereas it
projects to coefficients one by one to get univariate polynomials
and finitely many candidates, we instead search all lists of polynomials
over Qbar and check exhaustiveness and accuracy by quantifier elimination
as above; termination by finiteness. Search only for lists without
duplicates, and simultaneously for the rational polynomial (check
it equals the product of those on the list).

All primitives above have ordinary algorithms:

* Enumerate and compute with algebraic numbers as pairs of real
  algebraic numbers in rational-polynomial/isolating-interval format.
  E.g., real quantifier elimination decides validity of codes,
  equality, etc.; one can find arithmetic results by search.
* For ACF quantifier elimination one can use univariate polynomial
  elimination (pseudo-division with degree cases).

## Formal proof of computability

We use the `Transcendence.Effective` infrastructure to prove actual
`Computable` (Mathlib) at the interface. In brief:

* `Eff` and `Can` describe the existence of **uniform** algorithms
  (`Partrec` realizers) using representations that need not assign
  a unique code to each input or output. See
  `Transcendence.Effective.Core`, `Transcendence.Effective.Tactic`.
* `AlgNormalization` ensures we can produce valid isolating
  interval codes. `EnumQbar` ensures that Qbar is effective; `K`
  becomes effective via its fixed identification `toQbar`.
  Both ingredients use the real quantifier elimination library.
* We use the ACF symbolic computation library. See
  `Transcendence.ACF.Defs`, `Transcendence.ACF.Core`.
  We work over one algebraically closed field `K`, interpreting
  constants from Qbar via the fixed identification (world `W`).
  The key point is `effective_criterion` in `GenusAndMarks`: algorithm
  taking c, m and a **symbolically given** polynomial p (valuation
  of indeterminates hidden); giving a symbolic description, i.e.
  formula, for whether p satisfies the criterion. The algorithm
  uses support bounds in its input and need *not* know whether
  the polynomial has degree m (nor does its correctness require this
  promise; of course the geometric interpretation
  of the criterion does require it).
* Thus we can also obtain ordinary decisional capability, by doing
  a symbolic computation at a valuation of empty arity on
  inputs effectively specified: using ACF quantifier elimination,
  we end up with a formula evaluable on the constants. This
  validates the checking procedure as a whole.
  See `Completeness`.
* `CurveEncoding` turns this into the final algorithm by unbounded search.
  Finally use `Transcendence.Effective.StandardCode` for conversion.
  The theorem is of existence nature as usual with `Computable`;
  there is no attempt to extract executable Lean code.

## Credits

Use of the provided Transcendence formalizations, including
proof patterns/snippets throughout. Specific code adaptation in
`Polynomial`.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Four
open Algorithm MvPolynomial OAI.NumberTheory.Transcendence.Effective

public theorem algorithm
    (bad : ℝ → Set Poly)
    (charac : ∀ c : ℝ, 1 < c → ∀ p : Poly, p ∈ bad c ↔ PlaneCurve p ∧
      ∃ g r : ℕ, g ≤ 1 ∧ r ≤ 4 * p.totalDegree ∧
        LowGenus.test g p.totalDegree r p ∧ c * (2 * (g : ℝ) - 2 + r) ≤ p.totalDegree)
    (fin : ∀ c, 1 < c → (bad c).Finite)
    (rat : ∀ c, 1 < c → ∃ q : MvPolynomial (Fin 2) ℚ,
      q.map (algebraMap ℚ K) = ∏ᶠ p ∈ bad c, p)
    (deg : ∃ d : ℕ → ℕ, Computable d ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ c : ℝ, 1 + 1 / n ≤ c → ∀ p ∈ bad c, p.totalDegree ≤ d n) :
    CanCompute toQbar bad := by
  have := EffQE.assemblyStep
  have := DNF.assemblyStepQE
  have := EffBaseStep.assemblyStep
  have := ESATheory.assemblyStep
  have := EnumQbar.assemblyStep
  have := OAI.NumberTheory.Transcendence.ACF.Logic.assemblyStep
  apply canCompute_of_check bad fin rat AlgNormalization.assemblyStep
  refine check_of_bound bad criterion ?_ effective_criterion (bound_of_reciprocal bad deg)
  rintro c hc _ p rfl
  rw [charac _ (by exact_mod_cast hc), criterion]
  apply and_congr_right
  intro _
  refine ⟨?_, ?_⟩
  · rintro ⟨g, r, hg, hr, h, hc⟩
    refine ⟨g, hg, r, hr, h, (Rat.cast_le (K := ℝ)).mp ?_⟩
    push_cast
    exact hc
  · rintro ⟨g, hg, r, hr, h, hc⟩
    refine ⟨g, r, hg, hr, h, ?_⟩
    have hc' := (Rat.cast_le (K := ℝ)).mpr hc
    push_cast at hc'
    exact hc'

end OAI.NumberTheory.Vojta.Unbounded.Four

module

public import OAI.NumberTheory.Vojta.Unbounded.Four.Plane.FunctionField
public import OAI.NumberTheory.Vojta.Unbounded.Four.MarkedDivisor
public import OAI.NumberTheory.Vojta.Unbounded.Four.Arithmetic

/-!
# The smallest exception (Theorem C)

* `K` fixed algebraic closure of ℚ, `coords x` the four coordinates,
  `U` the boundary complement.
* `Curve` represents an irreducible plane curve (over `K`) meeting `U`
  by its normalized irreducible equation in this chart; projective
  closure understood. `Curve.m` is its plane degree (total degree).
* We use classical function-field definitions on the normalization:
  the field `Fn` of the irreducible plane equation, genus by Riemann
  spaces, points by places. Marks are points above boundary: the four
  coordinate functions have nonconstant vector of orders there
  (after making minimum zero, some coordinate vanishes).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

/-- Normalization genus. -/
def Curve.g (s : Curve) : ℕ := genus s.Fn

/-- Number of distinct geometric points of the normalization over the boundary. -/
def Curve.r (s : Curve) : ℕ := (marks s.f).ncard

/-- Both tests include equality. -/
def Box (c : ℝ) (s : Curve) : Prop :=
  s.g = 0 ∧ (s.m : ℝ) ≥ c * ((s.r : ℝ) - 2) ∨
  s.g = 1 ∧ (s.m : ℝ) ≥ c * (s.r : ℝ)

/-- Normalized equations passing the test. -/
def bad (c : ℝ) : Set Poly :=
  {p | ∃ s : Curve, Box c s ∧ s.poly = p}

/-- The claimed locus: union in U. -/
def exceptional (c : ℝ) : Set (Fin 2 → K) :=
  ⋃ p ∈ bad c, locus p

def equation (c : ℝ) : Poly := ∏ᶠ p ∈ bad c, p

/-- Zariski closed subset of U. -/
def Closed (Z : Set (Fin 2 → K)) : Prop :=
  ∃ ps : Set Poly, Z = {x | U x ∧ ∀ p ∈ ps, MvPolynomial.eval x p = 0}

/-- Inequality on a set (intersected with U). For number fields inside K,
coordinates in E. -/
def Estimate (c : ℝ) (S : Set (Fin 2 → K)) : Prop :=
  ∀ u : ℝ, 0 < u → ∃ C : ℝ, ∀ (E : Num) [NumberField E] (x : Fin 2 → K),
    U x → x ∈ S → (∀ i, coords x i ∈ E) →
      hgt (coords x) ≤ c * rad E (coords x) + C * cost u E

/-- Unbounded excess on the curve (even in intersection with any
basic open meeting the curve here), already over a fixed field. -/
def Forced (c : ℝ) (s : Curve) : Prop :=
  ∃ (E : Num) (_hE : NumberField E),
    ∀ (M : ℝ) (p : Poly), (locus s.poly \ locus p).Nonempty →
      ∃ x ∈ locus s.poly \ locus p, (∀ i, coords x i ∈ E) ∧
        c * rad E (coords x) + M < hgt (coords x)

/-- The closed exception result at c. -/
structure Smallest (c : ℝ) : Prop where
  /-- Finitely many such curves. -/
  finite : (bad c).Finite
  /-- Their product equation is nonzero and cuts out their union. -/
  nonzero : equation c ≠ 0
  union_eq : exceptional c = locus (equation c)
  /-- Defined over ℚ. -/
  rational : ∃ q : MvPolynomial (Fin 2) ℚ,
    MvPolynomial.map (algebraMap ℚ K) q = equation c
  closed : Closed (exceptional c)
  proper : ∃ x, U x ∧ x ∉ exceptional c
  /-- Not even a nonempty relatively open finite set in this locus. -/
  no_isolated : ∀ p : Poly, (exceptional c \ locus p).Nonempty →
    (exceptional c \ locus p).Infinite
  /-- The inequality holds outside. -/
  upper : Estimate c (exceptional c)ᶜ
  /-- Smallest among all closed exceptions. -/
  minimal : ∀ Z, Closed Z → Estimate c Zᶜ → exceptional c ⊆ Z
  /-- Curve-wise versions. -/
  good : ∀ s : Curve, ¬ Box c s → Estimate c (locus s.poly)
  forced : ∀ s : Curve, Box c s → Forced c s

end OAI.NumberTheory.Vojta.Unbounded.Four

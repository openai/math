module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.TorusSpecialization
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod
public import Mathlib.RingTheory.Nilpotent.Exp
import OAI.NumberTheory.Transcendence.Shared.Grid.Matrix

/-!
# Controlled arithmetic arcs

The arc construction combines local polynomial interpolation with an
archimedean approximation to the exponential graph. The interface records
the rational polynomial, its denominator and height bounds, and the graph
estimate needed in the rank argument.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ArithmeticArcs

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open MvPolynomial Filter

local notation "τ" => tatePeriod
local notation "Poly" => MvPolynomial Unit
local notation "Form(" n ")" => MvPolynomial (Coord n) ℤ

/-- A helper for using the archimedean condition in jets. -/
lemma exp_of_nil {A : Type*} [Ring A] [TopologicalSpace A] [IsTopologicalRing A]
    [Algebra ℚ A] {x : A} (hx : IsNilpotent x) : NormedSpace.exp x = IsNilpotent.exp x :=
  Grid.exp_of_pow_zero ℚ (pow_nilpotencyClass hx)

/-- Pointwise exponential reparametrization by log-increments. -/
def moved {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    {n : ℕ} (x : Coord n → ℂ) (W : Coord n → A) (j : Coord n) : A :=
  x j • NormedSpace.exp (τ • W j)

/-- Archimedean bounds for the exponential graph and the contact equations.

* `T` is an infinitesimal thickening of a point `t`;
* `x` is the point on the arc over `t`;
* `moved x W` is close to the lift along the arc to `T`;
* `graph` asserts near-exactness of the functional identity;
* `marked` and `charge` approximate restrictions from ambient
  to `T`, respectively for coordinates and for contact equations.
-/
structure Near
    {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [Algebra ℚ A]
    {n w : ℕ}
    (bound err : ℝ) (R : ℕ)
    (stamp : Fin w → Form(n)) (g : Poly ℤ)
    (Xbar : Coord n → Poly ℚ) (Q : Fin w → Poly ℚ)
    (x : Coord n → ℂ) (T : A) (W : Coord n → A) : Prop where
  point (j) : ‖x j‖ ≤ 2
  log (j) : ‖Complex.log (x j)‖ ≤ 2
  increment (j) : ‖W j‖ ≤ 1
  norm_Xbar (j) : ‖aeval (fun _ => T) (Xbar j)‖ ≤ bound
  norm_Q (j) : ‖aeval (fun _ => T) (Q j)‖ ≤ bound
  graph (i) :
    ‖(τ • W (.inl i) + algebraMap ℂ A (Complex.log (x (.inl i)))) -
      (moved x W (.inr i) - 1)‖ ≤ err
  marked (j) : ‖aeval (fun _ => T) (Xbar j) - moved x W j‖ ≤ err
  charge (j) : ‖aeval (fun _ => T) g ^ R * aeval (fun _ => T) (Q j) -
    aeval (moved x W) (stamp j)‖ ≤ err

variable {I : Type} {c : GrowthScale I} {p n : ℕ} [Fact p.Prime] {z : Fin n → ℂ_[p]}
    {t : ℂ_[p]} {tc : ℂ} {L w : ℕ}

/-- Degree, norm, and denominator bounds for a family of rational polynomials. -/
structure Cost (c : GrowthScale I) (D0 : I → ℕ) (f : I → Poly ℚ) : Prop where
  degree : c.Rate (fun i => ((f i).totalDegree : ℝ)) (1 - c.a / 2)
  norm : c.Rate (fun i => Real.log (1 + ‖f i‖)) (1 - c.a / 2)
  clears : ∀ᶠ i in c.U, ∃ P : Poly ℤ, P.map (Int.castRingHom ℚ) = (D0 i : ℚ) • f i

/-- An approximating arc with rational jet and division polynomials,
coefficient bounds, and archimedean error estimates for the contact equations. -/
structure ControlledArc (R : ℕ) (P : Packet c z t tc L)
    (stamp : I → Fin w → Form(n)) where
  base : Calibration.Base P
  D0 : I → ℕ
  denom (i) : base.D i = D0 i ^ (R + 1)
  /-- Its R-th power vanishes through the common t-jet. -/
  g : Poly ℤ
  /-- At the common parameter (so the R-th power gives zero in the low-order jet). -/
  root : aeval (fun _ => tc) g = 0
  g0 : aeval (fun _ => (0 : ℤ)) g ≠ 0
  /-- Truncated coordinates. -/
  Xbar : I → Coord n → Poly ℚ
  /-- Approximate quotients of stamp restrictions by g^R. -/
  Q : I → Fin w → Poly ℚ
  cost_Xbar (j) : Cost c D0 (fun i => Xbar i j)
  cost_Q (j) : Cost c D0 (fun i => Q i j)
  arch {A : Type} [NormedCommRing A] [NormedAlgebra ℂ A] [Algebra ℚ A]
      [CompleteSpace A] [NormOneClass A] (π : A →ₐ[ℂ] ℂ) (hπ : ∀ s, ‖π s‖ ≤ ‖s‖) :
    ∀ᶠ i in c.U, ∀ σ : OAI.NumberTheory.Transcendence.Schanuel.Places.Arch,
      (∀ j, ‖σ (P.b i j)‖ ≤ Real.exp (c.k i ^ (c.a / 100))) →
      ∀ T : A, ‖T‖ ≤ Real.exp (-(c.k i ^ (2 * c.a / 3))) →
      ∃ W : Coord n → A, (∀ j, π (W j) = 0) ∧
        Near (Real.exp (c.k i)) (Real.exp (-(c.k i ^ (1 + c.a / 10))))
          R (stamp i) g (Xbar i) (Q i) (base.arc i σ (π T)) T W

class HasControlledArcs : Prop where
  exists_controlledArc {p n : ℕ} [Fact p.Prime] (z : Fin n → ℂ_[p]) (hz : ∀ j, IsAlgebraic ℚ_[p] (z j))
      (R : ℕ) (hR : 0 < R) (e : ProductFormula.PadicAlgEquiv p) :
    ∃ (j : ℕ) (tc : ℂ), IsAlgebraic ℚ tc ∧
      ∀ {I : Type} (c : GrowthScale I) (L) (P : Packet c (fun i => (p : ℂ_[p]) ^ j * z i) (e tc) tc L)
        {w : ℕ} (stamp : I → Fin w → Form(n)),
        (∀ l, c.Sub (fun i => ((stamp i l).totalDegree : ℝ))) →
        (∀ l, c.Sub (fun i => Real.log (1 + ‖stamp i l‖))) →
        (∀ᶠ i in c.U, ∀ l, aeval (P.b i) (stamp i l) = 0) →
        Nonempty (ControlledArc R P stamp)

end OAI.NumberTheory.Transcendence.PadicSchanuel.ArithmeticArcs

module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgMonomial
public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgCoeff
public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgScheme
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Parameter space of surface equations

The conventions at the start of §Distance to the Noether--Lefschetz locus.

Use Euclidean distance on ordinary monomial coefficients, **not** up to
scaling. Smoothness is `MumfordTate.H.CI.Eqns.Good`, i.e., the projective scheme cut
out by the equation is smooth of the prescribed dimension 2.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface
open MumfordTate.H.CI

/-- The fixed degree. -/
structure Deg where
  d : ℕ
  ge : 4 ≤ d

namespace Deg

variable (n : Deg)

/-- Primitive middle rank (formula). -/
def b : ℕ := n.d * (n.d ^ 2 - 4 * n.d + 6) - 3

/-- Geometric genus (formula). -/
def p : ℕ := (n.d - 1).choose 3

/-- A single degree d equation in four variables. -/
abbrev fmt : Format := ⟨2, 1, fun _ => n.d, fun _ => le_trans (by decide) n.ge⟩

/-- Monomial indices. -/
abbrev Index := n.fmt.Coeffs

/-- Coefficient space. -/
abbrev Space := EuclideanSpace ℂ n.Index

/-- Equation with specified coefficients. -/
def eqn : n.Space ≃L[ℂ] Eqns n.fmt ℂ :=
  (EuclideanSpace.equiv n.Index ℂ).trans
    ((Eqns.coeffIso _ _).symm.toContinuousLinearEquiv)

theorem coeffIso_eqn (s : n.Space) (i) :
    Eqns.coeffIso _ _ (n.eqn s) i = s i := by
  change Eqns.coeffIso _ _
    ((Eqns.coeffIso _ _).symm (EuclideanSpace.equiv _ _ s)) i = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Parameter space of coefficient pairs u,v. -/
abbrev pairSpace : Scheme := Sp (MvPolynomial (Bool × n.Index) ℚ)

/-- Rational pair read as a complex parameter: coefficients u + i v. -/
def readPair (P : Sp ℚ ⟶ n.pairSpace) : n.Space :=
  let q := Sp.pre P
  .toLp _ (fun i => (q (MvPolynomial.X (false, i)) : ℂ) +
    Complex.I * (q (MvPolynomial.X (true, i)) : ℂ))

/-- Hilbert set: the rational pairs in a nonempty open at which a given
connected finite étale cover has connected fiber. We also include Zariski
density in that open. -/
def IsHilbert (S : Set n.Space) : Prop :=
  ∃ (B X : Scheme) (j : B ⟶ n.pairSpace) (f : X ⟶ B),
    Nonempty B ∧ IsOpenImmersion j ∧ ConnectedSpace X ∧ IsFinite f ∧ Etale f ∧
    Dense {b : B | ∃ P : Sp ℚ ⟶ B, b = P default ∧ ConnectedSpace (pullback P f : Scheme)} ∧
    S = {s | ∃ P : Sp ℚ ⟶ B, s = n.readPair (P ≫ j) ∧ ConnectedSpace (pullback P f : Scheme)}

end Deg

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface

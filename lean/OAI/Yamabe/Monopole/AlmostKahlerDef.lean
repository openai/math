module

public import OAI.Yamabe.Rn.Coordinates
public import OAI.Yamabe.Manifolds.Gram.Forms
public import OAI.Yamabe.Manifolds.Alternating.Forms
public import OAI.Yamabe.Monopole.CalibrationTorsion

/-! Twisted almost-Kähler data consist of a scalar weight and an orbit of forms under sign and phase changes. The orbit includes the Kähler form, a complex volume form and two torsion forms. -/

namespace OAI

/-!
# Twisted almost-Kähler geometry: pointwise data

 The unoriented sign is on the Kähler form, not on
the four-manifold. `TwistedAlmostKahler E` encodes, on a tangent space E, the data needed
by the calibrated equations (the metric and orientation are separate).
The tripod is the set of simultaneous possible values of

* Kähler form ω
* complex volume form β
* torsions N₀ = dβ + iα ∧ β and N = N₀ + d log(q) ∧ β,

where α is real with dα = ω. This set will be a phase-and-sign orbit.
Together with positive scalar q these records form the geometry; they
pull back strictly and suffice to recover α given β, in valid geometries.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Yamabe.Monopole
open Manifolds
open Complex (I)

/-- Raw calibrated geometry at a point. -/
@[ext] structure TwistedAlmostKahler (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  q : ℝ
  formOrbit : Set (Alternating E ℝ 2 × Alternating E ℂ 2 × Alternating E ℂ 3 × Alternating E ℂ 3)

namespace TwistedAlmostKahler

variable {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

instance : Inhabited (TwistedAlmostKahler E) := ⟨⟨0, ∅⟩⟩

/-- Set of Kähler forms (the two signs). -/
def axis (a : TwistedAlmostKahler E) : Set (Alternating E ℝ 2) := Prod.fst '' a.formOrbit

/-- Linear pullback. -/
def pull (L : E →L[ℝ] F) (a : TwistedAlmostKahler F) : TwistedAlmostKahler E where
  q := a.q
  formOrbit := (fun t => (Alternating.pull L t.1, Alternating.pull L t.2.1,
    Alternating.pull L t.2.2.1, Alternating.pull L t.2.2.2)) '' a.formOrbit

/-- Complex conjugation. -/
def bar {n : ℕ} (N : Alternating E ℂ n) : Alternating E ℂ n :=
  Alternating.map (Complex.conjCLE : ℂ →L[ℝ] ℂ) N

/-- Phase and sign orbit. -/
def orbit (ω : Alternating E ℝ 2) (β : Alternating E ℂ 2) (N₀ N : Alternating E ℂ 3) :
    Set (Alternating E ℝ 2 × Alternating E ℂ 2 × Alternating E ℂ 3 × Alternating E ℂ 3) :=
  {t | ∃ z : ℂ, ‖z‖ = 1 ∧
    (t = (ω, z • β, z • N₀, z • N) ∨
     t = (-ω, z • bar β, z • bar N₀, z • bar N))}

/-- Induced metric of a coframe. -/
def gram (θ : E →L[ℝ] E4) : Gram E := Gram.pull θ (Gram.std E4)

/-- One-forms θⱼ. -/
def co (θ : E →L[ℝ] E4) (j : Fin 4) : Alternating E ℝ 1 :=
  Alternating.of1 (Rn.proj j ∘L θ)

/-- Combine two real forms. -/
def zip {n : ℕ} (a b : Alternating E ℝ n) : Alternating E ℂ n :=
  Alternating.map Complex.ofRealCLM a + I • Alternating.map Complex.ofRealCLM b

/-- Kähler form in an adapted coframe. -/
def omega (θ : E →L[ℝ] E4) : Alternating E ℝ 2 :=
  Alternating.scalarWedge (co θ 0) (co θ 1) + Alternating.scalarWedge (co θ 2) (co θ 3)

/-- Complex volume in an adapted coframe. -/
def beta (θ : E →L[ℝ] E4) : Alternating E ℂ 2 :=
  Alternating.wedge (ContinuousLinearMap.mul ℝ ℂ) (zip (co θ 0) (co θ 1))
    (zip (co θ 2) (co θ 3))

/-- Construct from coframe and torsions. -/
def ofFrame (θ : E →L[ℝ] E4) (q : ℝ) (N₀ N : Alternating E ℂ 3) : TwistedAlmostKahler E :=
  ⟨q, orbit (omega θ) (beta θ) N₀ N⟩

/-- Replication of metric and tripod in a coframe. -/
structure Represents (g : Gram E) (a : TwistedAlmostKahler E)
    (θ : E →L[ℝ] E4) (N₀ N : Alternating E ℂ 3) : Prop where
  inv : θ.IsInvertible
  metric : g = gram θ
  formOrbit : a.formOrbit = orbit (omega θ) (beta θ) N₀ N

/-- Four coefficients of the pairing N ∧ ·. -/
def wedgeCoefficients (θ : E →L[ℝ] E4) (N : Alternating E ℂ 3) : Calibration.WedgeCoefficients :=
  WithLp.toLp 2 (fun j => -(Alternating.scalarWedge (co θ j) N)
    (fun k => θ.inverse (E4.basis k)))

/-- Three torsion sizes used in bounds. -/
@[ext] structure Torsion where
  /-- Norm of bare torsion N₀. -/
  bare : ℝ
  /-- Norm of weighted torsion N. -/
  norm : ℝ
  /-- Size of P-coupled part of N. -/
  p : ℝ

/-- Formula for torsion sizes in a coframe. -/
def sizes (θ : E →L[ℝ] E4) (N₀ N : Alternating E ℂ 3) : Torsion :=
  ⟨‖wedgeCoefficients θ N₀‖, ‖wedgeCoefficients θ N‖, Calibration.short (wedgeCoefficients θ N)⟩

open Classical in
/-- Torsion sizes of twisted almost-Kähler data (independent of representative coframe). -/
def torsion (g : Gram E) (a : TwistedAlmostKahler E) : Torsion :=
  if h : ∃ t, ∃ θ N₀ N, Represents g a θ N₀ N ∧ t = sizes θ N₀ N
  then h.choose else ⟨0, 0, 0⟩

/-- Pointwise quantitative bounds. B is chosen first; C may depend also on
a precision parameter. -/
structure Bound (B C : ℝ) (g : Gram E) (a : TwistedAlmostKahler E) : Prop where
  q : a.q ∈ Set.Icc B⁻¹ B
  bare : (torsion g a).bare ≤ C
  norm : (torsion g a).norm ≤ B
  p : (torsion g a).p ≤ 0.8

end TwistedAlmostKahler
end Yamabe.Monopole

end

end OAI

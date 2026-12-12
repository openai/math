module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PlaneLabels
public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Mathlib.Analysis.Meromorphic.Basic

/-!
# Odd and second-order theta

Definitions and statements of scalar formulas used with the theta matrix
(*Arithmetic estimates* §F9, *p-adic Schanuel* appendix).
-/

@[expose] public section

noncomputable section

open Metric Filter Set
open scoped Matrix MatrixGroups Topology UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open scoped Real

def e (z : ℂ) : ℂ := Complex.exp (2 * π * Complex.I * z)

def thetaTerm (τ : ℍ) (z : ℂ) (n : ℤ) : ℂ :=
  e ((n+1/2:ℂ)^2 * τ/2 + (n+1/2:ℂ) * (z+1/2))

def theta (τ : ℍ) (z : ℂ) : ℂ := ∑' n, thetaTerm τ z n

def evenTerm (τ : ℍ) (z : ℂ) (j : Bool) (n : ℤ) : ℂ :=
  e ((2*n+j.toNat:ℂ)^2 * τ/4 + (2*n+j.toNat:ℂ) * z)

def even (τ : ℍ) (z : ℂ) (j : Bool) : ℂ := ∑' n, evenTerm τ z j n

/-- The function S of §F9. -/
def oddNorm (τ : ℍ) (v : Plane ℝ) : ℂ :=
  e (v true * Z τ v / 2) * theta τ (Z τ v) / ModularForm.eta τ

/-- Components of R. -/
def evenNorm (τ : ℍ) (v : Plane ℝ) (j : Bool) : ℂ :=
  e (v true * Z τ v) * even τ (Z τ v) j / ModularForm.eta τ

def sign (σ : Bool) : ℝ := if σ then -1 else 1

def raw (τ : ℍ) (v w : Plane ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun σ j => e (bracket v (sign σ • w)) * evenNorm τ (v + sign σ • w) j /
    oddNorm τ v ^ 2

def rawZ (τ : ℍ) (z : ℂ) (w : Plane ℝ) (σ j : Bool) : ℂ :=
  e (2 * sign σ * w true * z + w true * Z τ w) *
  (ModularForm.eta τ * even τ (z + sign σ * Z τ w) j / theta τ z ^ 2)

def secondBernoulli (t : ℝ) : ℝ := t^2 - t + 1/6

def siegelFactor (q x : ℂ) (m : ℕ) : ℂ :=
  (1 - q^(m+1) * x) * (1 - q^(m+1) * x⁻¹)

/-- Convention of *Arithmetic estimates* §F9, `v` has coordinates in label order. -/
def siegel (τ : ℍ) (v : Plane ℝ) : ℂ :=
  -e ((secondBernoulli (v true):ℂ) * τ / 2 + v false * (v true - 1:ℂ) / 2) *
  (1 - e (Z τ v)) * ∏' m, siegelFactor (e τ) (e (Z τ v)) m

def siegelOrder (v : Plane ℝ) : ℝ := secondBernoulli (Int.fract (v true)) / 2

/-- Scalar formulas and determinant identity, *Arithmetic estimates* §F9 and *p-adic Schanuel* appendix. -/
class Jacobi : Prop where
  theta_sum (τ z) : Summable (thetaTerm τ z)
  even_sum (τ z j) : Summable (evenTerm τ z j)
  theta_one (τ : ℍ) (z : ℂ) : HasSum
    (fun n : ℕ => 2 * (-1)^n * e ((n+1/2:ℂ)^2 * τ/2) *
      Complex.sin ((2*n+1:ℂ) * (π*z)))
    (-theta τ z)
  theta_two (τ : ℍ) (z : ℂ) : HasSum
    (fun n : ℕ => 2 * e ((n+1/2:ℂ)^2 * τ) * Complex.cos ((2*n+1:ℂ) * (2*π*z)))
    (even τ z true)
  theta_three (τ : ℍ) (z : ℂ) : HasSum
    (fun n : ℕ => 2 * e ((n+1:ℂ)^2 * τ) * Complex.cos ((2*(n+1):ℂ) * (2*π*z)))
    (even τ z false - 1)
  theta_holo (τ) : Differentiable ℂ (theta τ)
  eta_ne (τ : ℍ) : ModularForm.eta τ ≠ 0
  siegel_prod (τ : ℍ) (v) : Multipliable (siegelFactor (e τ) (e (Z τ v)))
  odd_eq (τ v) : oddNorm τ v = Complex.I * siegel τ v

  siegel_lead {v} (hv : v ∉ range inc) : ∃ c : ℂ, c ≠ 0 ∧
    Tendsto (fun τ => siegel τ v * e (- (siegelOrder v:ℂ) * τ)) UpperHalfPlane.atImInfty (𝓝 c)
  siegel_cusp {v} (hv : v ∉ range inc) {m : ℕ} (hm : 0 < m) (h : (m:ℝ) • v ∈ range inc) :
    ∃ (n : ℕ) (k : ℤ) (u : ℂ → ℂ), 0 < n ∧ (k:ℝ)/n = siegelOrder v ∧
      DifferentiableOn ℂ u (ball 0 1) ∧ u 0 ≠ 0 ∧
      ∀ τ, siegel τ v = let t := e ((τ:ℂ)/n); t ^ k * u t
  raw_eq (τ v w σ j) : raw τ v w σ j = rawZ τ (Z τ v) w σ j
  meromorphic (τ w σ j) : Meromorphic (fun z => rawZ τ z w σ j)
  theta_zero (τ z) : theta τ z = 0 ↔ ∃ v, z = Z τ (inc v)
  theta_deriv {τ z} (h : theta τ z = 0) : ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt (theta τ) d z
  addition (τ z u) :
    even τ (z+u) false * even τ (z-u) true -
    even τ (z+u) true * even τ (z-u) false = theta τ (2*z) * theta τ (2*u)
  half_pair :
    BijOn (fun (n,m) => ((n+m-1)/2,(n-m-1)/2))
      {i : ℤ × ℤ | Odd (i.1+i.2)} univ
  half_term (τ : ℍ) (z u : ℂ) (n m : ℤ) (h : Odd (n+m)) :
    let s := (n+m-1)/2
    let t := (n-m-1)/2
    n + m = 2*s+1 ∧ n - m = 2*t+1 ∧
    (-1:ℂ)^n * e ((n:ℂ)^2 * τ/4 + (n:ℂ) * (z+u)) *
        e ((m:ℂ)^2 * τ/4 + (m:ℂ) * (z-u)) =
      thetaTerm τ (2*z) s * thetaTerm τ (2*u) t
  det (τ v w) :
    (raw τ v w).det =
      oddNorm τ ((2:ℝ) • v) * oddNorm τ ((2:ℝ) • w) / oddNorm τ v ^ 4
  rawZ_holo {τ z} (h : theta τ z ≠ 0) (w σ j) :
    DifferentiableAt ℂ (fun u => rawZ τ u w σ j) z
  distortion (K : Set ℍ) (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ τ ∈ K, ∀ v,
      C⁻¹ * gap v ≤ ‖oddNorm τ v‖ ∧ ‖oddNorm τ v‖ ≤ C * gap v ∧
      ∀ j, ‖evenNorm τ v j‖ ≤ C

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

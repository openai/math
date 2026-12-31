module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Test

/-!
Fixed choices of plane tests for the moment comparison.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle

abbrev Plane := Fin 2 → ℝ
abbrev Test₂ := Test (Fin 2)
abbrev Pay := Test₂ →ₗ[ℝ] ℝ

def sgn (σ : Bool) : ℤ := if σ then -1 else 1

/-- Integer parameter for sign σ and size n. False gives +n; true gives −n. -/
def signed (σ : Bool) (n : ℕ) : ℤ := sgn σ * n

def lo : ℝ := 999/1000
def hi : ℝ := 1001/1000

def axis (σ : Bool) : Fin 2 := if σ then 1 else 0
def u (σ : Bool) : Plane := Pi.single (axis σ) 1
def v (σ : Bool) : Plane := u (!σ)

/-- Identity in the unused block. -/
def dummy : Test₂ := Pi.single 1 1

def x (σ : Bool) : Test₂ := probe 0 (u σ)
def y (σ : Bool) : Test₂ := probe 0 (lo • v σ)
def z (σ : Bool) : Test₂ := mix 0 (u σ) (lo • v σ)

def A (σ : Bool) : Test₂ := x σ + dummy + y σ
def B (σ : Bool) : Test₂ := x σ + dummy + probe 0 (hi • v σ)

/-- Vectors for the cost allocations. -/
def plusVec (σ j : Bool) : Plane := u σ + (sgn j * hi) • v σ
def minusVec (σ k : Bool) : Plane := u σ + (sgn k * lo) • v σ

def plus (σ j : Bool) : Test₂ :=
  (2:ℝ)⁻¹ • (probe 0 (plusVec σ j) + dummy)
def minus (σ k : Bool) : Test₂ :=
  (2:ℝ)⁻¹ • (probe 0 (minusVec σ k) + dummy)

/-- Primitive directions perpendicular to the cost allocation probes. -/
def plusDir (σ j : Bool) : Fin 2 → ℤ :=
  Pi.single (axis σ) 1001 + Pi.single (axis (!σ)) (-1000 * sgn j)
def minusDir (σ k : Bool) : Fin 2 → ℤ :=
  Pi.single (axis σ) 999 + Pi.single (axis (!σ)) (-1000 * sgn k)

/-- Anchor edges in the 2×2 incidence graph. -/
def Edge (j k : Bool) : Prop := j = false ∨ k = false

end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

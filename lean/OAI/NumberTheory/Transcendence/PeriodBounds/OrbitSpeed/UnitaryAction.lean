module

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.SignReversal

/-!
# The two-wire signature-(1,1) action

Explicit coordinates to facilitate in particular the integrality tests of Lemma G.10.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec
open scoped MatrixGroups ComplexConjugate

def rotA (g : SL(2, ℝ)) : ℂ :=
  ⟨(g.val 0 0 + g.val 1 1) / 2, (g.val 0 1 - g.val 1 0) / 2⟩

def rotB (g : SL(2, ℝ)) : ℂ :=
  ⟨(g.val 1 1 - g.val 0 0) / 2, (g.val 0 1 + g.val 1 0) / 2⟩

def twoByTwo (a b c d : ℂ) : Matrix Bool Bool ℂ :=
  Matrix.of (fun i j => bif i then (bif j then d else c) else (bif j then b else a))

def wireRot (g : SL(2, ℝ)) : Matrix Bool Bool ℂ :=
  twoByTwo (rotA g) (rotB g) (conj (rotB g)) (conj (rotA g))

def labelRot (g : SL(2, ℝ)) : Matrix (Bool × Bool) (Bool × Bool) ℝ :=
  realify (twoByTwo (conj (rotA g)) (-conj (rotB g)) (-rotB g) (rotA g))

def cayley : Matrix Bool Bool ℂ :=
  (Real.sqrt 2)⁻¹ • twoByTwo 1 1 (-Complex.I) Complex.I

/-- On labels: from two wires to two copies in the elliptic basis.
Input order `(wire, re/im)`. Output order `(copy, label coord)`. -/
def toF : Matrix (Bool × Bool) (Bool × Bool) ℝ :=
  Matrix.of fun i j => realify (cayley.map conj) (i.2, i.1) j

open scoped UpperHalfPlane
local notation "Sl" => SL(2, ℝ)
local notation "I₀" => UpperHalfPlane.I

structure UnitaryActionLaws : Prop where
  wire_mul (f g : Sl) : wireRot (f * g) = wireRot f * wireRot g
  wire_one : wireRot 1 = 1
  cayley_unitary : star cayley * cayley = 1
  wire_elliptic (g : Sl) :
    ((motion g)⁻¹).transpose.map Complex.ofReal * cayley = cayley * wireRot g
  phase (z : ℂ) (h : ‖z‖ = 1) : ∃ g : Sl, g • I₀ = I₀ ∧ wireRot g = twoByTwo z 0 0 (conj z)
  stabilizer (g : Sl) :
    g • I₀ = I₀ ↔ ∃ z : ℂ, ‖z‖ = 1 ∧ wireRot g = twoByTwo z 0 0 (conj z)

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec

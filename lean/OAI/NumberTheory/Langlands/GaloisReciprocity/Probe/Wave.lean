module

public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Data
public import Mathlib.Analysis.Real.Sqrt

/-!
# Probe coefficient wiring

Column (cold) at a positive label uses x−y, row (hot) uses conjugate x+y.
At a negative label swap. The column vector and row covector are scaled separately
for ℓ-adic use; thus incidence tests by `wave` are unaffected by primitivity.
Scalings are by an ℓ-dominant coefficient itself in order to stay in CM numbers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open scoped ComplexConjugate

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} {S : OpenSubgroup (AbsGal ℚ)}

/-- Plus sign on cold column. -/
def Modulation.plus (m : Modulation S) (g : S) : Bool := decide (m.b g < 0)

namespace ProbeData

variable (d : ProbeData ι S)

/-- Block sizes. -/
abbrev size (i : d.I ⊕ d.J) : ℕ := (d.V i).dim

/-- Normalized coefficients at the complex comparison. -/
def wave (plus : Bool) (g : S) (i : d.I ⊕ d.J) : ℂ :=
  Sum.elim (d.x g) (fun j => if plus then d.y g j else -d.y g j) i /
    Real.sqrt 2 / Real.sqrt (d.size i)

@[simp] theorem wave_inl (plus g i) :
    d.wave plus g (.inl i) = d.x g i / Real.sqrt 2 / Real.sqrt (d.size (.inl i)) := rfl

@[simp] theorem wave_inr (plus g j) :
    d.wave plus g (.inr j) = (if plus then d.y g j else -d.y g j) /
        Real.sqrt 2 / Real.sqrt (d.size (.inr j)) := rfl

/-- Multiplier by which to make coefficients primitive.
Pick any maximal coefficient once for each vector. -/
def pivotScalar (ι : QpBar ℓ ≃+* ℂ) {I : Type} (z : I → ℂ) : ℂ := by
  classical
  exact if h : ∃ i, ∀ j, ‖ι.symm (z j)‖ ≤ ‖ι.symm (z i)‖ then (z h.choose)⁻¹ else 1

/-- Cold scalar. -/
def coldScalar (plus : Bool) (g : S) := pivotScalar ι (d.wave plus g)

/-- Hot scalar (using opposite vector). -/
def hotScalar (plus : Bool) (g : S) := pivotScalar ι (fun i => conj (d.wave (!plus) g i))

/-- Primitive cold coefficient. -/
def coldCoeff (plus : Bool) (g : S) (i : d.I ⊕ d.J) :=
  d.coldScalar plus g * d.wave plus g i

/-- Primitive hot coefficient (uses the opposite vector and conjugation). -/
def hotCoeff (plus : Bool) (g : S) (i : d.I ⊕ d.J) :=
  d.hotScalar plus g * conj (d.wave (!plus) g i)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData

module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.Rep
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PP
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.BC
public import Mathlib.LinearAlgebra.Dual.BaseChange

/-!
# Effective denominators at all primes: specification

At given truncation length, find a common denominator for p-adic
comparison on a de Rham class over ℚ. Integrality is tested on
functionals dual to the étale lattice.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry Module
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence

open Deep Arith.Local

namespace Deep.PP

def IsDenomHere (pp : PP) {p : ℕ} [Fact p.Prime] {X : Cell (SchFT (Qpbar p))}
    {i : ℤ} (x : X.HD i) (r N : ℕ) : Prop :=
  ∀ f : Dual ℚ_[p] (X.ET p i),
    (∀ z : X.ETZ p i, ‖f (1 ⊗ₜ[ℤ_[p]] z)‖ ≤ 1) →
    N • f.baseChange (BD p) (pp.full p X i x) ∈ BD.jetInt p r

def IsDenom (pp : PP) {X : Cell (SchFT ℚ)}
    {i : ℤ} (x : X.HD i) (r N : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (u : ℚ →+* Qpbar p),
    pp.IsDenomHere ((X.bc (Sp.map u)).pullD i x) r N

end Deep.PP

namespace Effective

class PPDenom (pp : PP) : Prop where
  find : Can (ALL (X : Cell (SchFT ℚ)) [CellRep X],
    cellData X ⟶ₑ INPUT (i : ℤ) (x : X.HD i) (r : ℕ),
      FIND N : ℕ, N ≠ 0 ∧ pp.IsDenom x r N)

end Effective
end OAI.NumberTheory.Transcendence

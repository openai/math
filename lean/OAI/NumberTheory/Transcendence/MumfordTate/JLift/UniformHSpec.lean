module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.H

open Polynomial

variable {Ω Γ : Type} [Field Ω] [LinearOrderedCommGroupWithZero Γ]

def adj (K : Subfield Ω) (x : Ω) : Subfield Ω := K ⊔ Subfield.closure {x}

def IntegralCoeffs (v : Valuation Ω Γ) {F : Subfield Ω} (P : F[X]) : Prop :=
  ∀ n, v (P.coeff n) ≤ 1

/-- The given functions can all be written in terms of one simple root. -/
def Certified (v : Valuation Ω Γ) (F : Subfield Ω) (s : Set Ω) (t : Ω) : Prop :=
  ∃ (P : F[X]), P.Monic ∧ Irreducible P ∧ IntegralCoeffs v P ∧
    v t ≤ 1 ∧ aeval t P = 0 ∧ v (aeval t (derivative P)) = 1 ∧
    ∀ f ∈ s, ∃ (a : F) (g h : F[X]), IntegralCoeffs v g ∧ IntegralCoeffs v h ∧
      v (aeval t g) = 1 ∧ v (aeval t h) = 1 ∧ f = a * (aeval t g / aeval t h)

/-- Henselian coordinate assertion in relative transcendence degree one. -/
class CoordTheorem : Prop where
  exists_coord {Ω Γ : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation Ω Γ) (K : Subfield Ω)
    [IsAlgClosed K] (w : Ω) (hw : w ∉ K)
    (s : Set Ω) (hs : s.Finite) (hs' : ∀ f ∈ s, IsAlgebraic (adj K w) f) :
    ∃ x t : Ω, x ∉ K ∧ IsAlgebraic (adj K w) x ∧ IsAlgebraic (adj K w) t ∧
      Certified v (adj K x) s t

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.H

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import OAI.Yamabe.Sobolev.WeightedModes
public import OAI.Yamabe.Sobolev.EvalDefs

namespace OAI

/-!
Tangential Fourier coefficients encode the trace of each normal derivative on the three-torus.
-/

public section
noncomputable section
open Yamabe.Sobolev
open scoped Real

namespace Yamabe.Boundary.TorusJet

/-- Prepend normal coordinate to a tangential triple. -/
abbrev prependNormal {α : Type*} (a : α) (b : Fin 3 → α) : Fin 4 → α :=
  Fin.cons a b

/-- Bulk field space (local shorthand). -/
abbrev Bulk (m : ℕ) (E : Type*) [NormedAddCommGroup E] :=
  Modes (Fin 4) E (m : ℝ)

/-- Trace space. Same as `Yamabe.Boundary.Trace`. -/
abbrev Edge (m : ℕ) (E : Type*) [NormedAddCommGroup E] :=
  Modes (Fin 3) E ((m : ℝ) - 1/2)

variable {E : Type*} [NormedAddCommGroup E]

/-- Fourier coefficients yielding smooth fields. -/
@[expose] def RapidDecay {ι : Type*} [Fintype ι] (u : (ι → ℤ) → E) : Prop :=
  ∀ s : ℝ, WeightedSquareSummable s u

variable [NormedSpace ℝ E]

/-- Tangential Hartley coefficient `k` on the slice of normal coordinate `t`.
Well-defined even at low regularity `m ≥ 1`, when the field needn't be continuous. -/
@[expose] def row (u : (Fin 4 → ℤ) → E) (k : Fin 3 → ℤ) (t : ℝ) : E :=
  ∑' n : ℤ, (Real.cos (2 * π * (n:ℝ) * t) • u (prependNormal n k) -
    Real.sin (2 * π * (n:ℝ) * t) • u (-(prependNormal n k)))

/-- Tangential coefficients of the normal jet component of order `i`. -/
@[expose] def traceCoefficient (u : (Fin 4 → ℤ) → E) (i : ℕ) (k : Fin 3 → ℤ) : E :=
  iteratedDeriv i (row u k) 0

open scoped Classical in
/-- Trace operator for the `i`th normal derivative.
Used only in range `i < m`. -/
def traceL (m i : ℕ) : Bulk m E →L[ℝ] Edge (m-i) E :=
  if h : ∃ L : Bulk m E →L[ℝ] Edge (m-i) E, ∀ u, (L u).coef = traceCoefficient u.coef i
  then h.choose else 0

theorem coef_traceL_of_exists {m i : ℕ}
    (h : ∃ L : Bulk m E →L[ℝ] Edge (m-i) E, ∀ u, (L u).coef = traceCoefficient u.coef i)
    (u : Bulk m E) : (traceL m i u).coef = traceCoefficient u.coef i := by
  rw [traceL, dite_eq_left h]
  exact h.choose_spec u

/-- Right inverse property for the joint trace (one column at a time),
preserving smoothness. -/
@[expose] def HasJointExtension (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ m i : ℕ, i < m →
    ∃ L : Edge (m-i) E →L[ℝ] Bulk m E,
      (∀ x j, j < m → traceCoefficient (L x).coef j = if j = i then x.coef else 0) ∧
      ∀ x, RapidDecay x.coef → RapidDecay (L x).coef

end Yamabe.Boundary.TorusJet

end

end

end OAI

module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.RootSpecialization
public import OAI.NumberTheory.Transcendence.Arith.Diophantine.Eliminate
public import Mathlib.Algebra.MvPolynomial.PDeriv
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.RootBounds
import OAI.NumberTheory.Transcendence.IteratedPeriods.ComparisonSheetHeight

/-!
Consolidating per-equation derivative argument from RotorProof
(see there/Heights.CoordsProof/Addendum for credits).
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open Arith.Elim MvPolynomial

public lemma Equations.Good.ne_pderiv {F σ ι : Type} [Field F] [Fintype ι]
    {idx : σ → ι} {e : Equations idx} {a : σ → F} (ha : e.Good a)
    {i : ι} {z} (hz : e.value i a z = 0) :
    aeval (snoc a z) (pderiv none (e.P i)) ≠ 0 := by
  rw [← eval_atTuple, OAI.NumberTheory.Transcendence.Arith.atTuple_pderiv_none, atTuple_eq_map]
  rw [← e.eval_poly] at hz
  exact (ha.separable i).eval₂_derivative_ne_zero (RingHom.id _) hz

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

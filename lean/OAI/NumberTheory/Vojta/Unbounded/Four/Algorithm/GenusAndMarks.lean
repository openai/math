module

public import OAI.NumberTheory.Vojta.Unbounded.Four.Algorithm.Completeness
public import OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.FirstOrderTest
public import OAI.NumberTheory.Vojta.Unbounded.Four.Plane.PlaneCurve
import OAI.NumberTheory.Vojta.Unbounded.Four.Algorithm.NormalizedPolynomials

/-!
# Symbolic description of the low-genus and mark tests
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.Algorithm

open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Transcendence.ACF
open LowGenus

@[local effect]
private lemma sd_empty : Can (constSym W (![] : Fin 0 → K)) := by
  eff_intro' Γ
  acf_rep
  eff_intro i
  eff_abort
  exact Fin.elim0 i

@[local effect]
private lemma sd_vector : Can (INPUT n : ℕ, mapper₂ W
    (fun (x : K) (y : Fin n → K) => Matrix.vecCons x y)) := by
  eff_intro' n Γ x y
  acf_rep
  eff_intro i
  beta_reduce
  eff_cases h : i = 0
  · eff
  · rw [h, Matrix.cons_val_zero]
    acf_eff
  · rw [← Fin.succ_pred i h, Matrix.cons_val_succ]
    acf_eff

variable [Logic]

attribute [local effect] sd_mv_irreducible sd_mv_monic

@[local effect]
private lemma sd_plane : Can (mapper W PlaneCurve) := by
  eff_intro' Γ p
  acf_via Irreducible p ∧ MonomialOrder.lex.Monic p ∧
    ∃ x, U x ∧ MvPolynomial.eval x p = 0
  · unfold U coords
    acf_eff
  · exact propext ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.irr, h.monic, h.meets⟩⟩

@[local effect]
private lemma sd_ev :
    Can (INPUT (g m : ℕ), mapper₂ W (@ev K _ g m)) := by
  unfold ev wt term Valid
  acf_eff

@[local effect]
private lemma sd_on : Can (INPUT g : ℕ, ALL (Γ : Scene W)
    (a b : K) (p : Fin 3 → K), arity Γ ⟶ₑ sd Γ a ⟶ₑ sd Γ b ⟶ₑ sd Γ p ⟶ₑ
    sd Γ (On g a b p)) := by
  unfold On
  acf_eff

@[local effect]
private lemma sd_test :
    Can (INPUT (g m r : ℕ), mapper W (@test K _ g m r)) := by
  unfold test Conditions Source Function.Injective
  acf_eff

/-- Predicate as a function of the degree. Intended on equations
of degree `m`. -/
@[expose] public def criterion (c : ℚ) (m : ℕ) (p : Poly) : Prop :=
  PlaneCurve p ∧
  ∃ g : ℕ, g ≤ 1 ∧
  ∃ r : ℕ, r ≤ 4 * m ∧ test g m r p ∧ c * (2 * (g : ℚ) - 2 + r) ≤ m

public theorem effective_criterion :
    Can (INPUT (c : ℚ) (m : ℕ), mapper W (criterion c m)) := by
  unfold criterion
  acf_eff

end OAI.NumberTheory.Vojta.Unbounded.Four.Algorithm

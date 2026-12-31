module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Tests
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.TestCone
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Basic
import Mathlib.Tactic.FinCases

/-! # The plane probes -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.ST

open Entangle
open scoped Matrix.Norms.Elementwise

abbrev K := tests (Fin 2)

lemma cone : Cone K := tests_cone _

lemma dum : dummy ∈ K := by
  intro b
  fin_cases b
  · simpa [dummy,sym_apply] using Matrix.PosSemidef.zero
  · simp [dummy,sym_apply,← two_smul ℝ,smul_smul,Matrix.PosSemidef.one]

variable (σ : Bool)

lemma x0 : x σ + dummy ∈ K := cone.add (probe_mem _ _) dum
lemma y0 : y σ ∈ K := probe_mem _ _

set_option backward.isDefEq.respectTransparency.types false in
lemma axes : x σ + dummy + x (!σ) = 1 := by
  ext b i j
  fin_cases b
  · simp [x,dummy,probe_apply,Matrix.vecMulVec_apply]
    cases σ <;> fin_cases i <;> fin_cases j <;> norm_num [u,axis]
  · simp [x,dummy,probe_apply]

lemma a : A σ ∈ interior K := by
  have e : A σ = (1-lo^2) • (x σ + dummy) + lo^2 • (1 : Test₂) := by
    rw [← axes σ,A,show y σ = lo^2 • x (!σ) from probe_smul ..]
    module
  rw [e]
  exact cone.add_int (cone.smul (by norm_num [lo]) (x0 σ))
    (cone.smul_int (by norm_num [lo]) one_interior)

def δ : ℝ := hi^2 / lo^2 - 1

lemma δ_bound : 0 < δ ∧ δ ≤ 1/100 := by norm_num [δ,hi,lo]

lemma b_eq : B σ = A σ + δ • y σ := by
  have e : 1+δ = hi^2/lo^2 := by rw [δ]; ring
  rw [B,A, add_assoc (x σ + _),show y σ + δ • y σ = (1+δ) • y σ by module, e,
    y,probe_smul,probe_smul,smul_smul,div_mul_cancel₀ _ (by norm_num [lo])]

lemma b : B σ ∈ interior K := by
  rw [b_eq,add_comm]
  exact cone.add_int (cone.smul δ_bound.1.le (y0 σ)) (a σ)

lemma plus0 j : plus σ j ∈ K :=
  cone.smul (by norm_num) (cone.add (probe_mem _ _) dum)

lemma minus0 k : minus σ k ∈ K :=
  cone.smul (by norm_num) (cone.add (probe_mem _ _) dum)

private lemma split (r : ℝ) :
    let t j := (2:ℝ)⁻¹ • (probe 0 (u σ + (sgn j * r) • v σ) + dummy)
    t false + t true = x σ + dummy + probe 0 (r • v σ) := by
  simp [sgn, ← sub_eq_add_neg,x,probe_add,probe_sub]
  module

lemma plus_sum : plus σ false + plus σ true = B σ := split σ hi
lemma minus_sum : minus σ false + minus σ true = A σ := split σ lo

end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.ST

module

public import OAI.NumberTheory.Langlands.PrimeDefs
import Mathlib.Data.Nat.Prime.Int

/-! # Basic properties of prime powers in explicit-formula normalization -/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open Set Filter Topology

variable (p : Nat.Primes) (m : Nat.Primes × ℕ+)

/-- Underlying prime power attached to the positive time. -/
def primeValue (m : Nat.Primes × ℕ+) : ℕ := (m.1 : ℕ) ^ (m.2 : ℕ)

lemma log_two_le_logPrime : Real.log 2 ≤ logPrime p :=
  Real.log_le_log (by norm_num) (by exact_mod_cast p.2.two_le)

lemma logPrime_pos : 0 < logPrime p :=
  (Real.log_pos (by norm_num : (1:ℝ) < 2)).trans_le (log_two_le_logPrime p)

lemma logPrime_le_primeTime : logPrime m.1 ≤ primeTime m :=
  le_mul_of_one_le_left (logPrime_pos m.1).le (by exact_mod_cast m.2.pos)

lemma log_two_le_primeTime : Real.log 2 ≤ primeTime m :=
  (log_two_le_logPrime _).trans (logPrime_le_primeTime m)

lemma primeTime_pos : 0 < primeTime m :=
  (logPrime_pos _).trans_le (logPrime_le_primeTime m)

lemma primeWeight_pos : 0 < primeWeight m :=
  mul_pos (logPrime_pos _) (Real.exp_pos _)

@[simp] lemma primeTime_one : primeTime (p,1) = logPrime p := by simp [primeTime]

lemma primeValue_pos : 0 < primeValue m := pow_pos m.1.2.pos _

lemma primeValue_injective : Function.Injective primeValue := by
  intro m n h
  have := m.1.2.pow_inj' n.1.2 m.2.pos.ne' n.2.pos.ne' h
  exact Prod.ext (Subtype.ext this.1) (PNat.coe_injective this.2)

lemma log_primeValue : Real.log (primeValue m) = primeTime m := by
  simp [primeValue, Real.log_pow, primeTime, logPrime]

lemma exp_primeTime : Real.exp (primeTime m) = primeValue m := by
  rw [← log_primeValue, Real.exp_log (by exact_mod_cast primeValue_pos m)]

lemma primeTime_injective : Function.Injective primeTime := by
  intro m n h
  apply primeValue_injective
  have := congrArg Real.exp h
  rwa [exp_primeTime, exp_primeTime, Nat.cast_inj] at this

lemma tendsto_primeTime : Tendsto primeTime cofinite atTop := by
  have hv : Tendsto primeValue cofinite atTop :=
    Nat.cofinite_eq_atTop ▸ primeValue_injective.tendsto_cofinite
  exact (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hv)).congr'
    (Eventually.of_forall log_primeValue)

lemma finite_primeTime_le (x : ℝ) : {m | primeTime m ≤ x}.Finite := by
  simpa only [not_lt] using
    eventually_cofinite.mp (tendsto_primeTime.eventually (eventually_gt_atTop x))

lemma finite_support_comp_primeTime {β : Type*} [Zero β] {f : ℝ → β}
    (hf : HasCompactSupport f) : (Function.support (fun m ↦ f (primeTime m))).Finite := by
  obtain ⟨x,hx⟩ := hf.bddAbove
  exact (finite_primeTime_le x).subset (fun _ hm ↦ hx (subset_tsupport f hm))

end OAI.NumberTheory.Langlands

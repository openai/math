module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.PNT

open Filter Real

/-- Logarithm of a prime. -/
def logp (p : Nat.Primes) : ℝ := log p.val

/-- Cumulative log-prime sum. -/
def W (x : ℝ) : ℝ := ∑' p : Nat.Primes, if logp p ≤ x then logp p else 0

/-- Qualitative PNT. -/
def Basic : Prop := (fun x => W x - exp x) =o[atTop] exp

/-- Effective PNT. -/
def Effective : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → |W x - exp x| ≤ C * exp (x / 2) * (1 + x) ^ 2

theorem logp_pos (p : Nat.Primes) : 0 < logp p := by
  exact log_pos (by exact_mod_cast p.property.one_lt)

theorem finite_logp_le (x : ℝ) : {p : Nat.Primes | logp p ≤ x}.Finite := by
  obtain ⟨n, hn⟩ := exists_nat_gt (exp x)
  apply Set.Finite.of_injOn _ Subtype.val_injective.injOn (Set.finite_Iio n)
  intro p (hp : logp p ≤ x)
  change p.val < n
  change log (p.val : ℝ) ≤ x at hp
  rw [log_le_iff_le_exp (by exact_mod_cast p.property.pos)] at hp
  exact_mod_cast hp.trans_lt hn

/-- Primes up to log-position x. -/
def primesLE (x : ℝ) : Finset Nat.Primes := (finite_logp_le x).toFinset

@[simp] theorem mem_primesLE {x : ℝ} {p : Nat.Primes} : p ∈ primesLE x ↔ logp p ≤ x :=
  Set.Finite.mem_toFinset _

theorem W_eq_sum (x : ℝ) : W x = ∑ p ∈ primesLE x, logp p := by
  rw [W, tsum_eq_sum (s := primesLE x)]
  · exact Finset.sum_congr rfl fun p hp => ite_eq_left (mem_primesLE.mp hp)
  · exact fun p hp => ite_eq_right (mt mem_primesLE.mpr hp)

/-- Primes in a half-open log-interval (x,y]. -/
def primesOC (x y : ℝ) : Finset Nat.Primes := primesLE y \ primesLE x

@[simp] theorem mem_primesOC {x y : ℝ} {p : Nat.Primes} :
    p ∈ primesOC x y ↔ x < logp p ∧ logp p ≤ y := by
  simp [primesOC, and_comm]

theorem sum_primesOC {x y : ℝ} (h : x ≤ y) :
    ∑ p ∈ primesOC x y, logp p = W y - W x := by
  rw [primesOC, Finset.sum_sdiff_eq_sub]
  · rw [W_eq_sum, W_eq_sum]
  · exact fun p hp => mem_primesLE.mpr ((mem_primesLE.mp hp).trans h)

theorem W_mono : Monotone W := by
  intro x y h
  rw [← sub_nonneg, ← sum_primesOC h]
  exact Finset.sum_nonneg fun p _ => (logp_pos p).le

theorem W_nonneg (x : ℝ) : 0 ≤ W x := by
  rw [W_eq_sum]
  exact Finset.sum_nonneg fun p _ => (logp_pos p).le

open scoped Topology

theorem Basic.tendsto_W (h : Basic) :
    Tendsto (fun t => W t / exp t) atTop (𝓝 1) := by
  unfold Basic at h
  simpa only [sub_div, div_self (exp_pos _).ne', sub_add_cancel, zero_add] using
    h.tendsto_div_nhds_zero.add_const 1

theorem Basic.tendsto_add_W (h : Basic) (x : ℝ) :
    Tendsto (fun t => W (t + x) / exp t) atTop (𝓝 (exp x)) := by
  rw [← one_mul (exp x)]
  refine Tendsto.congr' ?_
    ((h.tendsto_W.comp (tendsto_atTop_add_const_right _ x tendsto_id)).mul_const _)
  refine Eventually.of_forall fun t => ?_
  simp only [Function.comp, id, exp_add]
  field_simp

theorem Basic.tendsto_add_sum (h : Basic) {x y : ℝ} (hxy : x ≤ y) :
    Tendsto (fun t => (∑ p ∈ primesOC (t + x) (t + y), logp p) / exp t) atTop (𝓝 (exp y - exp x)) := by
  simp_rw [fun t : ℝ => sum_primesOC (add_le_add_right hxy t), sub_div]
  exact (h.tendsto_add_W y).sub (h.tendsto_add_W x)

theorem Basic.prime (h : Basic) {x y : ℝ} (hxy : x < y) :
    ∀ᶠ t in atTop, ∃ p : Nat.Primes, t + x < logp p ∧ logp p < t + y := by
  obtain ⟨z, hz₁, hz₂⟩ := exists_between hxy
  filter_upwards [(h.tendsto_add_sum hz₁.le).eventually
    (lt_mem_nhds (sub_pos.mpr (exp_lt_exp.mpr hz₁)))] with t ht
  obtain ⟨p, hp⟩ : (primesOC (t + x) (t + z)).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty] at hn
    simp [hn] at ht
  rw [mem_primesOC] at hp
  exact ⟨p, hp.1, hp.2.trans_lt (add_lt_add_right hz₂ _)⟩

end OAI.NumberTheory.RankCircuits.PNT

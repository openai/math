module
public import OAI.NumberTheory.RankCircuits.NSA.Analytic
public import OAI.NumberTheory.RankCircuits.Trop

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA

/-- Internal primes index. Use `p : HPrime` for dot notation. -/
abbrev hPrimes : NSA.Obj := fixed Nat.Primes
abbrev HPrime : Type := hPrimes

namespace HPrime

variable (p : HPrime)

@[internal] def nat : ℕˢ := ★(p.val)
@[internal] def num : ℝˢ := p.nat
@[internal] def log : ℝˢ := hlog p.num

theorem nat_two_le : 2 ≤ p.nat := by
  standardize
  exact p.2.two_le

@[trop_trigger num] theorem num_two_le : 2 ≤ p.num := by
  standardize
  exact_mod_cast p.2.two_le

theorem nat_pos : 0 < p.nat := lt_of_lt_of_le (by norm_num) p.nat_two_le
theorem num_pos : 0 < p.num := by trop

@[trop_trigger log] theorem log_bounds : 1/2 ≤ p.log ∧ p.log ≤ p.num := by
  have h := p.num_two_le
  standardize with h
  constructor
  · have t : 1/2 ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
    exact t.trans (Real.log_le_log (by norm_num) h)
  · exact Real.log_le_self (by linarith)

theorem log_pos : 0 < p.log := by trop

end HPrime
end OAI.NumberTheory.RankCircuits

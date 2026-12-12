module

public import OAI.NumberTheory.Transcendence.Exponential.BasicExclusion
public import OAI.NumberTheory.Transcendence.Exponential.ME.Spec
import OAI.NumberTheory.Transcendence.Arith.Scale.Algebraic

/-! From degree-one separation to exclusion. -/

public section

namespace OAI.NumberTheory.Transcendence.Exponential

open Complex Arith ME

theorem _root_.Transcendental.zpow {K L : Type*} [Field K] [Field L] [Algebra K L] {x : L}
    (hx : Transcendental K x) {m : ℤ} (hm : m ≠ 0) : Transcendental K (x ^ m) := by
  obtain (m|m) := m
  · change (m : ℤ) ≠ 0 at hm
    change Transcendental K (x ^ (m : ℤ))
    rw [zpow_natCast]
    apply hx.pow
    omega
  intro h
  apply hx.pow (Nat.succ_pos m)
  rw [zpow_negSucc] at h
  simpa only [inv_inv] using h.inv

lemma excludes_mixed {x : ℂ} (hx : ∀ α : qbar, Separated (x * exp α)) (σ : Scale) (β : qbar)
    {m : ℤ} (hm : m ≠ 0) : Transcendental σ.S (σ.ι (x ^ m * exp β)) := by
  have eq : exp β = exp (β / m : qbar) ^ m := by
    rw [← exp_int_mul]
    congr 1
    push_cast
    field_simp
  rw [eq, ← mul_zpow, map_zpow₀]
  exact (σ.transcendental_of_sep (hx _)).zpow hm

theorem BasicExclusion.assemblyStep (te : TateSeparation) (ex : ExpSeparation) :
    BasicExclusion := by
  intro σ β hβ m
  by_cases hm : m = 0
  · rw [hm, zpow_zero, div_one]
    exact σ.transcendental_of_sep (ex β hβ)
  rw [div_eq_mul_inv, mul_comm, ← zpow_neg]
  exact excludes_mixed te σ β (neg_ne_zero.mpr hm)

end OAI.NumberTheory.Transcendence.Exponential

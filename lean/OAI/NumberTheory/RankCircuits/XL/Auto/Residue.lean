module

public import OAI.NumberTheory.RankCircuits.XL.North.Prime
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Instances.ZMod

/-!
# Local residue tools
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

variable (p : Primes) (n : ℕ)

/-- Local residue. -/
abbrev residue : ℤ_[p] →+* ZMod (p.val ^ n) := PadicInt.toZModPow n


lemma residue_eq_zero_iff (x : ℤ_[p]) :
    residue p n x = 0 ↔ (p.val : ℤ_[p]) ^ n ∣ x := by
  rw [← RingHom.mem_ker, residue, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

lemma residue_eq_iff (x y : ℤ_[p]) :
    residue p n x = residue p n y ↔ (p.val : ℤ_[p]) ^ n ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]

lemma residue_eq_iff_norm (x y : ℤ_[p]) :
    residue p n x = residue p n y ↔ ‖x - y‖ ≤ (p.val : ℝ) ^ (-n : ℤ) := by
  rw [residue_eq_iff, PadicInt.norm_le_pow_iff_mem_span_pow,
    Ideal.mem_span_singleton]

lemma continuous_residue : Continuous (residue p n) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [Metric.ball_mem_nhds x
    (show 0 < (p.val : ℝ) ^ (-n : ℤ) by exact zpow_pos (by exact_mod_cast p.property.pos) _)] with y hy
  rw [residue_eq_iff_norm, ← dist_eq_norm]
  exact (Metric.mem_ball.mp hy).le

lemma castHom_residue {m n : ℕ} (h : m ≤ n) (x : ℤ_[p]) :
    ZMod.castHom (pow_dvd_pow p.val h) _ (residue p n x) = residue p m x :=
  PadicInt.cast_toZModPow m n h x

lemma padic_isUnit_natCast :
    IsUnit (n : ℤ_[p]) ↔ ¬ p.val ∣ n := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff, p.property.coprime_iff_not_dvd]

lemma padic_isUnit_prime {p q : Primes} (h : p ≠ q) :
    IsUnit (q.val : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff,
    Nat.coprime_primes p.property q.property]
  exact fun e => h (Subtype.ext e)

lemma padic_not_isUnit (x : ℤ_[p]) : ¬IsUnit x ↔ (p.val : ℤ_[p]) ∣ x := by
  rw [PadicInt.not_isUnit_iff, PadicInt.norm_lt_one_iff_dvd]

lemma toZMod_eq_zero (x : ℤ_[p]) :
    PadicInt.toZMod x = 0 ↔ (p.val : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

lemma padic_isUnit (x : ℤ_[p]) : IsUnit x ↔ PadicInt.toZMod x ≠ 0 := by
  rw [Ne, toZMod_eq_zero, ← padic_not_isUnit, not_not]

lemma castHom_residue_prime (h : n ≠ 0) (x : ℤ_[p]) :
    ZMod.castHom (dvd_pow_self p.val h) _ (residue p n x) = PadicInt.toZMod x := by
  let a := (residue p n x).val
  have e : residue p n x = residue p n (a : ℤ_[p]) := by simp [a]
  have e' : PadicInt.toZMod x = PadicInt.toZMod (a : ℤ_[p]) := by
    rw [← sub_eq_zero, ← map_sub, toZMod_eq_zero]
    exact (dvd_pow_self _ h).trans ((residue_eq_iff p n _ _).mp e)
  rw [e, e', map_natCast, map_natCast, map_natCast]

lemma isUnit_residue (h : n ≠ 0) (x : ℤ_[p]) :
    IsUnit (residue p n x) ↔ IsUnit x := by
  refine ⟨fun u => ?_, fun u => u.map _⟩
  rw [padic_isUnit, ← castHom_residue_prime p n h]
  exact (u.map _).ne_zero

lemma continuous_toZMod :
    Continuous (PadicInt.toZMod : ℤ_[p] →+* ZMod p.val) := by
  simp_rw [show ⇑PadicInt.toZMod = fun x : ℤ_[p] =>
    ZMod.castHom (dvd_pow_self p.val (one_ne_zero (α := ℕ))) (ZMod p.val) (residue p 1 x)
    from funext fun x => (castHom_residue_prime p 1 one_ne_zero x).symm]
  exact Continuous.comp continuous_of_discreteTopology (continuous_residue p 1)

end OAI.NumberTheory.RankCircuits.XL.Auto

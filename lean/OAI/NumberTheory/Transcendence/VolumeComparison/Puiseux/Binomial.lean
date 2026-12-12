module

public import Mathlib.RingTheory.PowerSeries.Binomial
public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.PoleCost
import OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals.SmallDivisors
import OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Binom
import OAI.NumberTheory.Transcendence.Deep.Leading.Spot

/-!
# Binomial coefficients at places

Local norm costs for a denominator `N`. We transfer the earlier
`OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals` bounds (ultimately via `PadicLogarithms.Torus`); and for
the special exponents `±1/N` we also record archimedean bounds
that deal with very long series at once. For *p-adic Schanuel* §10 and *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux

open Arith Real

def wild (v : Option Nat.Primes) (N : ℕ) : ℝ :=
  if v = none then 1 else -log ‖(N : completedAt v)‖

variable {v : Option Nat.Primes} {N : ℕ}

@[simp] lemma wild_none (N) : wild none N = 1 := rfl

lemma wild_nonneg (v N) : 0 ≤ wild v N := by
  unfold wild
  split
  · simp
  · rename_i hv
    let := completedAt.isUltrametricDist hv
    exact neg_nonneg.mpr (log_nonpos (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ..))

lemma infinity_le_wild (v N) : infinity v ≤ wild v N := by
  by_cases hv : v = none
  · subst v; simp
  · rw [infinity, ite_eq_right hv]; exact wild_nonneg ..

lemma through_complex (v) :
    ∃ (φ : completedAt v ≃+* ℂ) (w : AbsoluteValue ℂ ℝ),
      (∀ x, w (φ x) = ‖x‖) ∧ (v ≠ none → IsNonarchimedean w) := by
  have hex : Nonempty (completedAt v ≃+* ℂ) := by
    cases v with
    | none => exact ⟨RingEquiv.refl _⟩
    | some p =>
      let : Fact p.val.Prime := ⟨p.property⟩
      exact Deep.Leading.cp_equiv _
  obtain ⟨φ⟩ := hex
  refine ⟨φ, (NormedField.toAbsoluteValue _).comp φ.symm.toRingHom.injective,
    fun x => ?_, fun hv x y => ?_⟩
  · change ‖φ.symm (φ x)‖ = _
    rw [φ.symm_apply_apply]
  · let := completedAt.isUltrametricDist hv
    change ‖φ.symm (x+y)‖ ≤ _
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max ..

lemma choose_bound (v : Option Nat.Primes) (N : ℕ) [NeZero N] (j : ℤ) (i : ℕ) :
    ‖((Ring.choose ((j:ℚ)/N) i : ℚ) : completedAt v)‖ ≤
      exp (infinity v * |(j:ℝ)| / N + 2 * wild v N * i) := by
  by_cases hv : v = none
  · subst v
    simp only [infinity_none, one_mul, wild_none, mul_one]
    exact (OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals.norm_choose ..).trans (exp_le_exp.mpr (by
      gcongr; exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)))
  obtain ⟨φ,w, hw, ha⟩ := through_complex v
  rw [← hw, map_ratCast, infinity, wild, ite_eq_right hv, ite_eq_right hv, zero_mul, zero_div, zero_add]
  refine (OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals.finite_choose (ha hv) j i).trans ?_
  rw [← hw, map_natCast φ]
  exact le_of_eq (congrArg exp (by ring))

private lemma abs_choose (x : ℚ) (hx : |x| ≤ 1) (i : ℕ) :
    |Ring.choose x (i+1)| ≤ |x| := by
  induction i with
  | zero => simp
  | succ i ih =>
    let n := i+1
    change |Ring.choose x (n+1)| ≤ _
    refine le_of_mul_le_mul_left ?_ (show (0 : ℚ) < ↑n+1 by positivity)
    calc
      (↑n + 1) * |Ring.choose x (n+1)| =
          |Ring.choose x n| * |x - ↑n| := by
        rw [← abs_mul, ← PadicLogarithms.Torus.succ_mul_choose, Nat.cast_add_one n, abs_mul,
          abs_of_pos (by positivity : (0 : ℚ) < n+1)]
      _ ≤ |x| * (↑n + 1) := by
        refine mul_le_mul ih ?_ (abs_nonneg _) (abs_nonneg _)
        simpa [add_comm] using
          (abs_sub x (n:ℚ)).trans (add_le_add hx le_rfl)
      _ = _ := mul_comm ..

lemma norm_choose_small (N : ℕ) [NeZero N] (j : ℤ) (hj : |j| ≤ 1) (i : ℕ) (hi : 0 < i) :
    ‖((Ring.choose ((j:ℚ)/N) i : ℚ) : ℂ)‖ ≤ 1 / N := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have hx : |(j:ℚ)/N| ≤ 1/N := by
    rw [abs_div, Nat.abs_cast]
    gcongr
    exact_mod_cast hj
  rw [Complex.norm_ratCast]
  have : 0 < N := NeZero.pos _
  have hn : (1:ℚ) / N ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by
    rw [one_mul]; exact_mod_cast NeZero.one_le)
  simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using
    Rat.cast_le (K := ℝ) |>.mpr ((abs_choose _ (hx.trans hn) i).trans hx)

end OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux

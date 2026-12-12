module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Degree
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.SharedFactors
public import OAI.NumberTheory.Vojta.Geometry.JetCounting.TypicalMonomials
import all OAI.NumberTheory.Vojta.Geometry.JetCounting.SimplexConcentration
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Effective grid concentration

For energy-bounded monomials in the positive slots, concentrate row
weight near a chosen center `k * B` to tolerance `B`, with `Q` times
as many typical as atypical monomials. Invoke `concentrated_of_rate`
from Vojta for this (which uses a *shifted* energy). Use explicit
integer constants/moments and harmonic series bounds to give explicit
choice of number of slots and lower bound on `B`.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial

open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

public lemma slots_ge (n k Q : ℕ) : 10 ^ 6 ≤ slots n k Q := by
  unfold slots
  apply le_trans (show 10^6 ≤ 3^20 from by norm_num)
  gcongr
  · norm_num

variable {α : Type} [Fintype α] {m p k B Q : ℕ}

lemma exp_le_three : Real.exp 1 ≤ 3 :=
  Real.exp_one_lt_d9.le.trans (by norm_num)

lemma bound_le : bound α + 1 ≤ coarse (Fintype.card α) := by
  have h := Real.exp_nat_mul 1 5
  rw [mul_one, Nat.cast_ofNat] at h
  unfold bound coarse
  rw [h]
  push_cast
  gcongr
  calc
    _ ≤ 2 * (3 : ℝ)^5 := by gcongr; exact exp_le_three
    _ ≤ _ := by norm_num

lemma le_oddH (n : ℕ) : 1/2 * n ≤ oddH (3 ^ n) := by
  have h : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact exp_le_three
  calc
    _ ≤ 1/2 * Real.log ↑(3 ^ n : ℕ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      gcongr
      exact le_mul_of_one_le_right (by positivity) h
    _ ≤ 1/2 * harmonic (3 ^ n) := by
      gcongr
      simpa only [Nat.floor_natCast] using log_le_harmonic_floor ↑(3 ^ n : ℕ) (by positivity)
    _ ≤ _ := by
      unfold harmonic
      push_cast
      rw [Finset.mul_sum, oddH, Fin.sum_univ_eq_sum_range (fun j => 1 / (2*(j : ℝ)+1))]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← one_div, div_mul_div_comm, one_mul]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma oddH_le : oddH m ≤ m := by
  calc
    _ ≤ ∑ _ : Fin m, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_left (by positivity)
    _ = _ := by simp

lemma concentrate_aux (hp : 0 < p) (hk : 0 < k) {R : ℝ} (hR : 1 ≤ R)
    (hc : (2*Q+1) * (bound α + 1) ≤ R)
    (hm : (2 : ℝ) * k * R ≤ oddH m)
    (hB : (m : ℝ) ^ 3 * (p : ℝ) ^ m ≤ B) :
    Concentrated α m p (k * (B : ℝ)) 0 (1 / k) Q (Q + 1) := by
  have : 0 < R := zero_lt_one.trans_le hR
  have hH : 0 < oddH m := lt_of_lt_of_le (by positivity) hm
  have : (0 : ℝ) < m := hH.trans_le oddH_le
  have : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hB
  have hD : 0 < k * (B : ℝ) := by positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine concentrated_of_rate (θ := 1/R) (by positivity) (by positivity) (by positivity)
    ((div_le_one (by positivity)).mpr hR) ?_ hp (div_pos hH hD) hD ?_
    (div_mul_cancel₀ _ hD.ne') (by positivity) ?_
  · field_simp
    linarith
  · field_simp
    calc
      _ ≤ (m : ℝ) * m^2 * (p : ℝ)^m := by gcongr; exact oddH_le
      _ = (m : ℝ)^3 * (p : ℝ)^m := by ring
      _ ≤ _ := hB.trans (le_mul_of_one_le_left (by positivity) hk1)
  · field_simp
    linarith

lemma concentrate (hp : 0 < p) (hk : 0 < k) (hm : m = slots (Fintype.card α) k Q)
    (hB : m ^ 3 * p ^ m ≤ B) :
    Concentrated α m p (k * (B : ℝ)) 0 (1 / k) Q (Q + 1) := by
  refine concentrate_aux hp hk (R := (2*(Q : ℝ)+1) * coarse (Fintype.card α)) ?_ ?_ ?_
    (by exact_mod_cast hB)
  · unfold coarse
    push_cast
    apply one_le_mul_of_one_le_of_one_le
    all_goals exact le_add_of_nonneg_left (by positivity)
  · exact mul_le_mul_of_nonneg_left bound_le (by positivity)
  · rw [hm, slots]
    refine le_trans ?_ (le_oddH _)
    push_cast
    linarith

public lemma grid (hp : 0 < p) (hk : 0 < k) (hm : m = slots (Fintype.card α) k Q)
    (hB : m ^ 3 * p ^ m ≤ B) :
    ∃ cut : ℝ, ∃ ok bad : Finset (Exps α m),
      Q * bad.card < ok.card ∧
      (∀ e, shiftEn p e ≤ cut ↔ e ∈ ok ∨ e ∈ bad) ∧
      ∀ e ∈ ok, ∀ i : α, |rowWt p i e - k * B| ≤ B := by
  classical
  obtain ⟨cut, g, hg, hc⟩ := concentrate hp hk hm hB
  let ok := good g p (k * (B : ℝ)) cut (1 / k)
  have sub : ok ⊆ g := Finset.filter_subset _ _
  refine ⟨cut, ok, g \ ok, ?_, ?_, ?_⟩
  · have : Q * g.card < (Q + 1) * ok.card := by
      simp only [zero_mul, Real.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
      rwa [← Nat.cast_lt (α := ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rwa [← Finset.card_sdiff_add_card_eq_card sub, mul_add, add_mul, one_mul,
      add_comm (Q * ok.card), Nat.add_lt_add_iff_right] at this
  · intro e
    rw [← hg, ← Finset.mem_union, Finset.union_sdiff_of_subset sub]
  · intro e he i
    obtain ⟨heg, he⟩ := Finset.mem_filter.mp he
    rw [err, one_div, inv_mul_cancel_left₀ (by positivity : (k:ℝ) ≠ 0)] at he
    apply le_trans _ ((le_add_of_nonneg_right (sub_nonneg.mpr ((hg e).mp heg))).trans he)
    unfold dev
    apply Finset.single_le_sum (f := fun j => |rowWt p j e - k * B|) (fun _ _ => abs_nonneg _)
    exact Finset.mem_univ i

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount

module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# Parameter budget for torus interpolation

For Paper 4, sm:sampler. Instead of a toric enlargement/curve, our interpolation
projection has coordinate degree `n` (after clearing a denominator of degree `r`).
`N` poles. Native projection degree `d`. Standard simplex linear scale `s`. Each pole
has reserved vanishing order through `q` inclusive. Depths satisfy `(q+1)*C < D`.

The order matters: `q` fixed large depending only on `r, ε`, then `C,D`, then
`d,s` (orientation may change), then arbitrarily small `j`. Avoid asymptotics:
take `N*d=L^r` exactly, with `j*L` slightly above `s`, and
`n=(q+r+1)L+1`. Size of order-`q` jet algebra is fixed `j`-independent.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cap

open Filter
open scoped Topology

/-- Parameter inequalities furnishing the right trial count and strict detection. -/
structure Budget (r q p d : ℕ) (ε s j : ℝ) where
  /-- Degree. -/
  n : ℕ
  /-- Number of trials. -/
  N : ℕ
  /-- Omission-polynomial degree bound (inclusive). -/
  m : ℕ
  prime_to : ¬ p ∣ n
  room : r + m + r * (d * (q+r).choose r) < n
  slots : N * (d * (q+r).choose r) ≤ (m+r).choose r
  count : j ^ r * N * d ≤ (1+ε) * s ^ r
  rate : s * (q+1) * (n:ℝ) ^ r < (n-r:ℝ) * j * (N * d * (q:ℝ) ^ r)

private lemma slots_aux (L q r : ℕ) :
    L ^ r * (q+r).choose r ≤ (L*(q+r)+r).choose r := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos r)
  rw [mul_left_comm, ← Nat.ascFactorial_eq_factorial_mul_choose,
    ← Nat.ascFactorial_eq_factorial_mul_choose]
  calc
    _ ≤ L ^ r * (q+r) ^ r := Nat.mul_le_mul_left _ (Nat.ascFactorial_le_pow_add _ _)
    _ ≤ (L * (q+r) + 1) ^ r := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (Nat.le_succ _) _
    _ ≤ _ := Nat.pow_succ_le_ascFactorial _ _

private lemma exists_step (m a : ℕ) (ha : 0 < a) (b c : ℝ) (hb : 0 < b) (hbc : b < c) :
    ∀ᶠ j in 𝓝[>] (0 : ℝ), ∃ L : ℕ, m < L ∧ a ∣ L ∧ b ≤ j*L ∧ j*L ≤ c := by
  have hsmall (u : ℝ) : Tendsto (fun j => j * u) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id'.mpr (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).mul_const u)
  filter_upwards [self_mem_nhdsWithin, (hsmall m).eventually (gt_mem_nhds hb),
    (hsmall a).eventually (gt_mem_nhds (sub_pos.mpr hbc))] with j hj hm hj'
  change 0 < j at hj
  change j * a < c - b at hj'
  change j * m < b at hm
  have hp : 0 < j * a := mul_pos hj (by exact_mod_cast ha)
  let k : ℕ := ⌈b/(j*a)⌉₊
  have hl : b ≤ j * ↑(a*k) := by
    rw [Nat.cast_mul, ← mul_assoc, ← div_le_iff₀' hp]
    exact Nat.le_ceil _
  refine ⟨a*k, ?_, dvd_mul_right _ _, hl, ?_⟩
  · exact_mod_cast lt_of_mul_lt_mul_left (hm.trans_le hl) hj.le
  · have h : (k:ℝ)-1 < b/(j*a) := sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one
      (div_nonneg hb.le hp.le))
    rw [Nat.cast_mul]
    linarith [(lt_div_iff₀ hp).mp h]


private lemma slack {r : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ β > (1:ℝ), β ^ r < 1+ε := by
  have : ∀ᶠ β in 𝓝[>] (1:ℝ), β ^ r < 1+ε :=
    ((continuous_pow r).continuousWithinAt).tendsto.eventually
      (gt_mem_nhds (by simpa))
  exact (eventually_mem_nhdsWithin.and this).exists

theorem budget (r : ℕ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    ∃ q > 0, ∀ p > 1, ∀ d > 0, ∀ s > 0,
      ∀ᶠ j in 𝓝[>] (0 : ℝ), Nonempty (Budget r q p d ε s j) := by
  obtain ⟨β,hβ,hβ'⟩ := slack (r := r) hε
  obtain ⟨α,hα,hα'⟩ := exists_between hβ
  have hα0 := lt_trans zero_lt_one hα
  obtain ⟨γ,hγ,hγ'⟩ := slack (r := r) (sub_pos.mpr hα)
  obtain ⟨q,hq⟩ := exists_nat_gt (((r:ℝ)+2)/(γ-1))
  have hqpos : 0 < (q:ℝ) := lt_trans (div_pos (by linarith) (by linarith)) hq
  have hqr : ((q:ℝ)+r+2) ^ r < α * (q:ℝ) ^ r := by
    calc
      _ ≤ (γ * q) ^ r := by
        gcongr; linarith [(div_lt_iff₀ (sub_pos.mpr hγ)).mp hq]
      _ < _ := by
        rw [mul_pow]
        exact mul_lt_mul_of_pos_right (by linarith) (pow_pos hqpos _)
  refine ⟨q, by exact_mod_cast hqpos, ?_⟩
  intro p hp d hd s hs
  filter_upwards [self_mem_nhdsWithin,
    exists_step (r + r * (d * (q+r).choose r)) (p*d) (by positivity) (α*s) (β*s)
      (mul_pos hα0 hs) (mul_lt_mul_of_pos_right hα' hs)] with j hj hstep
  change 0 < j at hj
  obtain ⟨L,hL,hdiv,hlo,hhi⟩ := hstep
  have dL : d ∣ L ^ r := dvd_pow (dvd_of_mul_left_dvd hdiv) hr.ne'
  obtain ⟨N,hN⟩ := dL
  have hNR : (N:ℝ) * d = L ^ r := by exact_mod_cast (mul_comm N d).trans hN.symm
  let n := L*(q+r+1)+1
  refine ⟨⟨n, N, L*(q+r), ?_, ?_, ?_, ?_, ?_⟩⟩
  · have : p ∣ L*(q+r+1) := dvd_mul_of_dvd_left (dvd_of_mul_right_dvd hdiv) _
    intro h
    exact (Nat.not_dvd_of_pos_of_lt (by omega) hp)
      ((Nat.dvd_add_iff_right this).mpr h)
  · dsimp [n]; rw [Nat.mul_add L (q+r), Nat.mul_one]; omega
  · rw [← mul_assoc, mul_comm N d, ← hN]
    exact slots_aux ..
  · rw [mul_assoc, hNR, ← mul_pow]
    calc
      _ ≤ (β*s)^r := by gcongr
      _ ≤ _ := by rw [mul_pow]; gcongr
  · rw [hNR]
    have hL1 : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
    have hn : (n:ℝ) = L*(q+r+1)+1 := by unfold n; push_cast; rfl
    calc
      _ ≤ s * (q+1) * ((L:ℝ)^r * (q+r+2)^r) := by
        rw [← mul_pow]; gcongr; linarith
      _ < s * (q+1) * ((L:ℝ)^r * (α*q^r)) := by
        have hLp : 0 < (L:ℝ) := by linarith
        gcongr
      _ = (q+1) * (α*s) * ((L:ℝ)^r * (q:ℝ)^r) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc
          _ ≤ (q+1) * (j*L) := by gcongr
          _ = ((q+1)*L) * j := by ring
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ hj.le
            linarith [mul_le_mul_of_nonneg_right hL1 (Nat.cast_nonneg (α := ℝ) r)]

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cap

module

public import OAI.Combinatorics.Langlands.GapSup
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Sparse rank-defect bound: lattice argument

See `rates:sparse` (Paper 4). We use a geometric simplification: at most one
competitor can't use its ordinary negative test against the singled-out extra
target. Insert these two first, using just that pair's distance gap.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open Combinatorics.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L] {I : Type*} {e : ℝ}

/-- Add a center having a separating cut. -/
theorem sparse_rank_cut {a k : L} {s : Finset I} {x : I → L}
    (ha : rk (a ⊓ k) ≤ e) (hx : ∀ i ∈ s, gap (x i) k ≤ e) :
    rk (a ⊓ s.sup x) ≤ (s.card + 1 : ℝ) * e := by
  have : gap (a ⊓ s.sup x) k ≤ s.card * e := by
    apply (gap_mono_left inf_le_right k).trans
    apply (gap_sup_left ..).trans
    simpa using Finset.sum_le_sum hx
  unfold gap at this
  linear_combination this + (rk_mono (inf_le_inf inf_le_left le_rfl)).trans ha

open Finset

/-- Defect after inserting a possible exceptional pair first. -/
theorem sparse_rank_defect (bot : rk (⊥ : L) = 0)
    (good : I → Prop)
    (triple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → good i ∨ good j ∨ good k)
    (x : I → L) (he : 0 ≤ e)
    (pair : ∀ i j, ¬ good i → ¬ good j → i ≠ j → rk (x i ⊓ x j) ≤ e)
    (many : ∀ (s : Finset I) i, i ∉ s → good i →
      rk (x i ⊓ s.sup x) ≤ (s.card + 1 : ℝ) * e)
    (s : Finset I) :
    ∑ i ∈ s, rk (x i) - rk (s.sup x) ≤ (s.card : ℝ)^2 * e := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : ∃ i ∈ s, good i
    · obtain ⟨i, hi, hg⟩ := h
      set t := s.erase i
      have hn : i ∉ t := notMem_erase _ _
      specialize ih t (erase_ssubset hi)
      rw [← insert_erase hi, sum_insert hn, card_insert_of_notMem hn, sup_insert, Nat.cast_add,
        Nat.cast_one]
      linear_combination ih + many t i hn hg - rk_sup_add_rk_inf (x i) (t.sup x) +
        mul_nonneg (Nat.cast_nonneg t.card) he
    push Not at h
    obtain hs | hs | hs : s.card = 0 ∨ s.card = 1 ∨ 1 < s.card := by omega
    · simp [card_eq_zero.mp hs, bot]
    · obtain ⟨i, rfl⟩ := card_eq_one.mp hs
      simpa using he
    · obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hs
      have hset : s = {i,j} := by
        ext k
        simp only [mem_insert, mem_singleton]
        refine ⟨fun hk ↦ ?_, by rintro (rfl|rfl) <;> assumption⟩
        by_contra! hn
        simpa [h k hk, h i hi, h j hj] using triple k i j hn.1 hn.2 hij
      specialize pair i j (h i hi) (h j hj) hij
      simp [hset, hij]
      linear_combination pair - rk_sup_add_rk_inf (x i) (x j) + 3*he

end OAI.NumberTheory.Langlands.LatticeModifications.Rates

/-!
## Sparse rank-defect bound: exponent arithmetic
-/


namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

variable {γ C m v w E cov : ℝ}

-- Normalize all variance/covariance letters by multiplying by the inverse variance unit r,
-- write all exponents after division by r.

theorem sparse_pair_exp (hg : 0 < γ) (hC : γ ≤ C) (hm : m * C ≤ γ^2 / 2000)
    (hv : v ≤ E + m) (hw : w ≤ E + m) (h : γ ≤ v + w - 2 * cov) :
    (v + w + 2 * cov)/8 - (E - m) ≤ -(E/2 + m) := by
  have hm' : m ≤ γ / 2000 := by
    rw [← mul_le_mul_iff_left₀ (hg.trans_le hC)]
    linear_combination hm + (γ/2000) * hC
  linarith

-- test estimate with t of either sign; c0 = normalized covariance cutoff
-- chosen between competing values.
private theorem step {c₀ t : ℝ} (hw : w ≤ E + C) (hc : c₀ ≤ -E + C + γ/2)
    (hv : v ≤ E + m) (ht0 : -(1/2:ℝ) ≤ t) (ht1 : t ≤ 1)
    (hm : 0 ≤ m) {d : ℝ} (h : t * (cov - c₀) ≤ -d) (hd : 0 ≤ d) :
    ((1+t)^2*v + t^2*w)/2 + (1+t)*t*cov - (1+t)*(E-m) - t*c₀ ≤
      -(E/2) + 4*m + t^2*(3*C+γ)/2 - d/2 := by
  have : 0 ≤ 1+t := by linarith
  have : (1+t)^2/2 + (1+t) ≤ (4:ℝ) := by nlinarith
  linear_combination
    (1+t)^2/2 * hv + t^2/2 * hw + t^2 * hc + (1+t)*h + d*ht0 + m*this

theorem sparse_test_exp (hg : 0 < γ) (hC : γ ≤ C)
    (m0 : 0 ≤ m) (hm : m * C ≤ γ^2 / 2000)
    {c₀ : ℝ} (hc : c₀ ≤ -E + C + γ/2)
    (hv : v ≤ E + m) (hw : w ≤ E + C)
    (sign : Prop) (h : sign → cov ≤ c₀ - γ/2) (h' : ¬sign → c₀ + γ/2 ≤ cov) :
    ∃ t : ℝ, 0 ≤ 1+t ∧ (sign → 0 ≤ t) ∧ (¬sign → t ≤ 0) ∧
      ((1+t)^2*v + t^2*w)/2 + (1+t)*t*cov - (1+t)*(E-m) - t*c₀ ≤ -(E/2 + m) := by
  have pos := hg.trans_le hC
  let s := γ/32 / C
  have hs : 0 < s := div_pos (by positivity) pos
  have small : s ≤ 1/2 := (div_le_iff₀ pos).mpr (by linarith)
  have sC : s * C = γ/32 := div_mul_cancel₀ _ pos.ne'
  have mγ : 5*m ≤ s * γ / 8 := by
    rw [← mul_le_mul_iff_left₀ pos]
    linear_combination 5*hm - (γ/8)*sC + (9/6400:ℝ) * sq_nonneg γ
  have hp : s ^ 2 * (3*C + γ) / 2 ≤ s*γ / 8 := by
    linear_combination s^2/2 * hC + (4*s)*sC + (2*s^2)*pos.le
  by_cases b : sign
  · refine ⟨s, by positivity, fun _ ↦ hs.le, fun hn ↦ (hn b).elim, ?_⟩
    refine (step hw hc hv (by linarith) (by linarith) m0 (d := s*γ/2)
      (by linear_combination s*h b) (by positivity)).trans ?_
    linear_combination hp + mγ
  · refine ⟨-s, by linarith, fun hb ↦ (b hb).elim, fun _ ↦ neg_nonpos.mpr hs.le, ?_⟩
    refine (step hw hc hv (by linarith) (by linarith) m0 (d := s*γ/2)
      (by linear_combination s*h' b) (by positivity)).trans ?_
    linear_combination hp + mγ

end OAI.NumberTheory.Langlands.LatticeModifications.Rates

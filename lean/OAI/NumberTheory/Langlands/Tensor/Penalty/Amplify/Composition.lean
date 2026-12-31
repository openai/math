module

public import OAI.NumberTheory.Langlands.Tensor.Penalty.Amplify.Geo
public import OAI.NumberTheory.Langlands.Tensor.Penalty.API
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Marginal asymptotic of weak compositions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Tensor.Penalty.Amplify

open Finset Filter Topology

open scoped BigOperators

/-- Probability of marginal ≥ k, for uniform weak compositions of d into n parts. -/
def tail (n d k : ℕ) : ℝ :=
  if k ≤ d then
    ((n+(d-k)-1).choose (d-k) : ℝ) / (n+d-1).choose d else 0

def marginal (n d k : ℕ) : ℝ := tail n d k - tail n d (k+1)

def compositionMean (n d : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑' k, marginal n d k * f k

section Counting

variable {W : Type} [Fintype W]

lemma card_mon (d : ℕ) :
    Fintype.card (Mon W d) = (Fintype.card W+d-1).choose d := by
  classical
  rw [← Sym.card_sym_eq_choose]
  apply Fintype.card_congr
  exact Equiv.trans ⟨fun a => ⟨a.val,a.property⟩, fun a => ⟨a.val,a.property⟩,
    fun _ => rfl, fun _ => rfl⟩ (Sym.equivNatSumOfFintype W d).symm

lemma expect_tail (d k : ℕ) (j : W) :
    (𝔼 a : Mon W d, if k ≤ a.val j then (1 : ℝ) else 0) =
      tail (Fintype.card W) d k := by
  classical
  rw [expect_eq_sum_div_card, tail, card_univ, card_mon]
  split_ifs with hk
  · -- The tail event ≃ monomials of reduced degree, by shaving k.
    let c (w : W) := if j = w then k else 0
    have cs : ∑ w, c w = k := by simp [c]
    congr 1
    rw [sum_boole, ← card_mon, ← Fintype.card_subtype]
    norm_cast
    have le (a : {a : Mon W d // k ≤ a.val j}) (w) : c w ≤ a.val.val w := by
      unfold c; split
      · subst w; exact a.property
      · simp
    refine Fintype.card_congr {
      toFun := fun a => ⟨fun w => a.val.val w - c w, by
        rw [sum_tsub_distrib _ (fun w _ => le a w), cs, a.val.property]⟩
      invFun := fun a => ⟨⟨fun w => a.val w + c w, by
        rw [sum_add_distrib, cs, a.property]; omega⟩, by simp [c]⟩
      left_inv := fun a => Subtype.ext (Mon.ext (funext fun w => Nat.sub_add_cancel (le a w)))
      right_inv := fun a => Mon.ext (funext fun _ => Nat.add_sub_cancel ..) }
  · rw [sum_eq_zero, zero_div]
    exact fun a _ => ite_eq_right fun h => hk (h.trans (a.le_degree j))

lemma expect_marginal (d k : ℕ) (j : W) :
    (𝔼 a : Mon W d, if a.val j = k then (1 : ℝ) else 0) =
      marginal (Fintype.card W) d k := by
  rw [marginal, ← expect_tail d k j, ← expect_tail d _ j, ← expect_sub_distrib]
  exact expect_congr rfl fun _ _ => by split_ifs <;> norm_num1 <;> omega

lemma expect_marginal_fn (d : ℕ) (j : W) (f : ℕ → ℝ) :
    (𝔼 a : Mon W d, f (a.val j)) =
      compositionMean (Fintype.card W) d f := by
  rw [compositionMean, tsum_eq_sum (s := range (d+1))]
  · simp_rw [← expect_marginal d _ j, expect_mul]
    rw [← expect_sum_comm]
    exact expect_congr rfl fun a _ => by
      simp [ite_mul, Nat.lt_succ_of_le (a.le_degree j)]
  · intro k hk
    rw [mem_range] at hk
    simp [marginal,tail,show ¬k ≤ d by omega,show ¬ k+1 ≤ d by omega]

lemma expect_sum_fn (d : ℕ) (f : ℕ → ℝ) :
    (𝔼 a : Mon W d, ∑ j, f (a.val j)) =
      Fintype.card W * compositionMean (Fintype.card W) d f := by
  rw [expect_sum_comm]; simp [expect_marginal_fn]

end Counting

/-- Ratio in the tail recursion. -/
def ratio (n d k : ℕ) : ℝ :=
  max ((d : ℝ) - k) 0 / (max ((d : ℝ) - k) 0 + (n-1))

variable {n : ℕ}

lemma tail_zero (hn : 1 < n) (d : ℕ) : tail n d 0 = 1 := by
  simp only [tail, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  exact div_self (by exact_mod_cast (Nat.choose_pos (by omega)).ne')

lemma tail_succ (hn : 1 < n) (d k : ℕ) :
    tail n d (k+1) = tail n d k * ratio n d k := by
  by_cases hk : k+1 ≤ d

  · have hkd : k ≤ d := by omega
    let m := d - (k+1)
    let a := n + m - 1
    have hr : ratio n d k = (↑(m+1 : ℕ) : ℝ) / ↑(a+1 : ℕ) := by
      rw [ratio,max_eq_left (sub_nonneg.mpr (by exact_mod_cast hkd))]
      rw [show m+1=d-k by omega, Nat.cast_sub hkd, show a+1=n+m by omega, Nat.cast_add]
      rw [show m=d-(k+1) by rfl, Nat.cast_sub hk]; push_cast; ring_nf
    rw [tail,tail,ite_eq_left hk,ite_eq_left hkd,hr, show n+(d-k)-1=a+1 by omega, show d-k=m+1 by omega]
    rw [div_mul_eq_mul_div, ← mul_div_assoc]
    congr 1
    rw [eq_div_iff (by positivity), mul_comm]
    exact_mod_cast Nat.add_one_mul_choose_eq a m
  · have hdk : d ≤ k := by omega
    rw [ratio,max_eq_right (sub_nonpos.mpr (by exact_mod_cast hdk)),zero_div,mul_zero,tail,
      ite_eq_right hk]

lemma tail_nn (n d k : ℕ) : 0 ≤ tail n d k := by unfold tail; split <;> positivity

/-- A uniform geometric majorant for the marginals. -/
lemma abs_marginal_le (hn : 1 < n) (d : ℕ) {r : ℝ} (hr : ratio n d 0 ≤ r) (hr1 : r ≤ 1)
    (k : ℕ) : |marginal n d k| ≤ r^k := by
  have h : (0:ℝ) < n-1 := sub_pos.mpr (by exact_mod_cast hn)
  have hr0 : 0 ≤ r := le_trans (by unfold ratio; positivity) hr
  have hc (j) : ratio n d j ≤ r := by
    apply le_trans _ hr
    have e : max ((d:ℝ)-j) 0 ≤ d := max_le (sub_le_self _ (by positivity)) (by positivity)
    rw [ratio,ratio,Nat.cast_zero,sub_zero,max_eq_left (show 0 ≤ (d:ℝ) by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have step (j) : tail n d (j+1) ≤ tail n d j * r := by
    rw [tail_succ hn]
    exact mul_le_mul_of_nonneg_left (hc j) (tail_nn ..)
  rw [marginal, abs_of_nonneg (sub_nonneg.mpr ((step k).trans
    (mul_le_of_le_one_right (tail_nn ..) hr1)))]
  refine (sub_le_self _ (tail_nn ..)).trans ?_
  induction k with
  | zero => rw [pow_zero,tail_zero hn]
  | succ k ih =>
    rw [pow_succ]
    exact (step k).trans (mul_le_mul_of_nonneg_right ih hr0)

/-- Marginal limit (including at limiting density zero). -/
theorem tendsto_compositionMean {n d : ℕ → ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hn : Tendsto n atTop atTop)
    (hd : Tendsto (fun i => (d i : ℝ) / n i) atTop (𝓝 a))
    {f : ℕ → ℝ} (hf : Slow f) :
    Tendsto (fun i => compositionMean (n i) (d i) f) atTop (𝓝 (geo a f)) := by
  have hnr : Tendsto (fun i => (n i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hne := hn.eventually (eventually_gt_atTop 1)
  have hr (k : ℕ) : Tendsto (fun i => ratio (n i) (d i) k) atTop (𝓝 (a/(a+1))) := by
    have h := (hd.sub (hnr.const_div_atTop (k : ℝ))).max (tendsto_const_nhds (x := (0 : ℝ)))
    rw [sub_zero,max_eq_left ha] at h
    have h' := (hnr.const_div_atTop (1 : ℝ)).const_sub (1 : ℝ)
    rw [sub_zero] at h'
    refine (h.div (h.add h') (by positivity)).congr' ?_
    filter_upwards [hne] with i hi
    have hn0 : 0 < (n i : ℝ) := by exact_mod_cast show 0 < n i by omega
    have hm := max_div_div_right hn0.le ((d i:ℝ)-k) 0
    rw [zero_div] at hm
    rw [ratio,Pi.div_apply, ← sub_div, show 1 - 1/(n i:ℝ) = ((n i:ℝ)-1)/n i by
      rw [sub_div,div_self hn0.ne'], hm]
    rw [← add_div, div_div_div_cancel_right₀ hn0.ne']

  have ht (k : ℕ) : Tendsto (fun i => tail (n i) (d i) k) atTop (𝓝 ((a/(a+1))^k)) := by
    induction k with
    | zero =>
      rw [pow_zero]
      exact tendsto_const_nhds.congr' (hne.mono fun _ hi => (tail_zero hi _).symm)
    | succ k ih =>
      rw [pow_succ]
      exact (ih.mul (hr k)).congr' (hne.mono fun _ hi => (tail_succ hi _ k).symm)
  obtain ⟨r, rlo, rhi⟩ := exists_between (norm_ratio_lt ha)
  have rpos := (norm_nonneg _).trans rlo.le
  rw [Real.norm_of_nonneg (by positivity)] at rlo
  have rs : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg rpos]
  unfold compositionMean geo
  refine tendsto_tsum_of_dominated_convergence (hf.summable_pow_mul rs).abs (fun k => ?_) ?_
  · have hw : geoWeight a k = (a/(a+1))^k - (a/(a+1))^(k+1) := by
      rw [geoWeight,pow_succ]
      field_simp; ring
    rw [hw]
    exact ((ht k).sub (ht (k+1))).mul_const _
  · filter_upwards [hne,(hr 0).eventually (ge_mem_nhds rlo)] with i hi h k
    rw [← Real.norm_eq_abs, norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((abs_marginal_le hi _ h rhi.le k).trans (le_abs_self _)) (norm_nonneg _)

end OAI.NumberTheory.Langlands.Tensor.Penalty.Amplify

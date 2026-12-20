module

public import OAI.NumberTheory.RankCircuits.Place.Trace
public import OAI.NumberTheory.RankCircuits.Place.API

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module Filter

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

namespace PadTrace

def stable (v : FinEmb K p) : Subgroup Gal(K/ℚ) where
  carrier := {σ | ∀ x, ‖v (σ x)‖ = ‖v x‖}
  one_mem' := fun _ => rfl
  mul_mem' {σ τ} h g := fun x => (h (τ x)).trans (g x)
  inv_mem' {σ} h x := by simpa using (h (σ⁻¹ x)).symm

lemma mem_stable (v : FinEmb K p) (σ : Gal(K/ℚ)) :
    σ ∈ stable v ↔ padAV (v.comp σ) = padAV v :=
  by rw [DFunLike.ext_iff]; rfl

variable [IsGalois ℚ K]


lemma stable_target {y : K} (hy : IsDual p y) (hne : y ≠ 0) (v : FinEmb K p) (z : ℚ)
    (hz : ‖(z : Cp p)‖ ≤ ‖v y‖) :
    ‖(finrank ℚ K : Cp p) * z‖ ≤ 1 := by
  classical
  have hp (w : FinEmb K p) : 0 < ‖w y‖ := norm_pos_iff.mpr ((map_ne_zero w).mpr hne)
  let x := (z : K) / y
  have hx : ‖v x‖ ≤ 1 := by
    rwa [show v x = z / v y by simp [x], norm_div, div_le_one (hp v)]
  obtain ⟨t,h,h'⟩ := weak_single v x hx (fun w => 1 / ‖w y‖) (fun w => one_div_pos.mpr (hp w))
  let f (σ : Gal(K/ℚ)) : Cp p := if σ ∈ stable v then z else 0
  have hb (σ : Gal(K/ℚ)) : f σ - v (σ (t * y)) ∈ cpInt p := by
    let w : FinEmb K p := v.comp σ
    change ‖f σ - w (t * y)‖ ≤ 1
    rw [norm_sub_rev, map_mul]
    unfold f
    split
    · rename_i hσ
      have e : w x * w y = z := by rw [← map_mul, div_mul_cancel₀ _ hne, map_ratCast]
      rw [← e, ← sub_mul, norm_mul, ← le_div_iff₀ (hp w)]
      exact (h w ((mem_stable ..).mp hσ)).le
    · rename_i hσ
      rw [sub_zero, norm_mul, ← le_div_iff₀ (hp w)]
      exact (h' w (mt (mem_stable ..).mpr hσ)).le
  have hsum : (∑ σ, f σ) ∈ cpInt p := by
    have ha : (∑ σ : Gal(K/ℚ), v (σ (t * y))) ∈ cpInt p := by
      rw [← map_sum, ← trace_eq_sum_automorphisms, eq_ratCast, map_ratCast]
      exact hy t
    rw [← sub_add_cancel (∑ σ, f σ) (∑ σ : Gal(K/ℚ), v (σ (t * y))), ← Finset.sum_sub_distrib]
    exact add_mem (sum_mem fun _ _ => hb _) ha
  have e : (∑ σ, f σ) = Nat.card (stable v) * z := by
    simp only [f, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [Nat.card_eq_fintype_card]
    congr 2
    exact (Fintype.card_subtype _).symm
  obtain ⟨n,hn⟩ := (stable v).card_subgroup_dvd_card
  rw [← IsGalois.card_aut_eq_finrank, hn, mul_comm _ n, Nat.cast_mul, mul_assoc, ← e]
  exact mul_mem (natCast_mem (cpInt p) _) hsum


lemma dual_bound {y : K} (hy : IsDual p y) (v : FinEmb K p) :
    ‖v (((p.val : ℚ) * finrank ℚ K) • y)‖ ≤ 1 := by
  have hd : (finrank ℚ K : Cp p) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℚ) (M := K)).ne'
  have hp : (p.val : Cp p) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  by_cases hn : y = 0
  · simp [hn]
  rw [Rat.smul_def, map_mul, map_ratCast, norm_mul]
  by_contra! h
  have e := stable_target hy hn v (((p.val : ℚ) * finrank ℚ K)⁻¹) (by
    rw [Rat.cast_inv, norm_inv, inv_eq_one_div, div_le_iff₀' (by push_cast; exact norm_pos_iff.mpr (mul_ne_zero hp hd))]
    exact h.le)
  push_cast at e
  rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hd, one_mul, norm_inv,
    inv_le_one₀ (norm_pos_iff.mpr hp)] at e
  exact (cp_p_lt p).not_ge e

open Real

lemma diff_bound :
    diffLog K p ≤ log p.val - log ‖(finrank ℚ K : Cp p)‖ := by
  have hd : 0 < (finrank ℚ K : ℝ) := by exact_mod_cast finrank_pos
  have h := discr_lb (K := K) p ((p.val : ℚ) * finrank ℚ K) (fun _ => dual_bound)
  push_cast at h
  rw [norm_mul, cp_norm_p] at h
  have hp : 0 < (p.val : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast p.prop.pos)
  have hd' : 0 < ‖(finrank ℚ K : Cp p)‖ := norm_pos_iff.mpr (by exact_mod_cast hd.ne')
  have h := log_le_log (pow_pos (mul_pos hp hd') _) h
  rw [log_pow, log_mul hp.ne' hd'.ne', log_inv] at h
  rw [diffLog, div_le_iff₀ hd]
  linarith

lemma nat_log_sum {n : ℕ} (hn : n ≠ 0) (s : Finset Nat.Primes) :
    - (∑ p ∈ s, log ‖(n : Cp p)‖) ≤ log n := by
  classical
  obtain ⟨t,ht⟩ := out_finset (cofinite_nat_unit hn)
  have h := rat_product_formula n
  push_cast at h
  rw [abs_of_nonneg (by positivity), finsum_eq_sum_of_support_subset _ (s := s ∪ t)] at h
  · rw [eq_neg_of_add_eq_zero_left h, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left)
    intro p _ _
    apply neg_nonneg.mpr; exact log_nonpos (norm_nonneg _) (natCast_mem (cpInt p) n)
  · intro p hp
    exact Finset.mem_union_right _ (by_contra fun hn => hp (by beta_reduce; rw [ht p hn, log_one]))

lemma rd_bound (s : Finset Nat.Primes) (hs : ∀ p, p ∉ s → Unram K p) :
    rdLog K ≤ log (finrank ℚ K) + ∑ p ∈ s, log p.val := by
  rw [rdLog_sum s hs]
  apply le_trans (Finset.sum_le_sum fun p _ => diff_bound (p := p) (K := K))
  rw [Finset.sum_sub_distrib, sub_eq_add_neg, add_comm]
  exact add_le_add (nat_log_sum finrank_pos.ne' s) le_rfl

end PadTrace

end OAI.NumberTheory.RankCircuits

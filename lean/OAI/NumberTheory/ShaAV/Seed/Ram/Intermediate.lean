module

public import OAI.NumberTheory.ShaFiniteness.Pad.API

/-!
# An ultrametric intermediate value lemma for polynomials

Given finitely many polynomials vanishing at a common center, we can
achieve any intermediate scale for the maximum norm of their evaluations
on a disc. We use an elementary closest-root argument.
-/

public section

namespace SAV.Ram

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness Polynomial

variable {p : Nat.Primes}

lemma norm_between (e : Pad p) {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) :
    ∃ x, r < ‖e x‖ ∧ ‖e x‖ < s := by
  obtain ⟨a, ha⟩ := NormedField.exists_lt_norm (Cp p) 1
  have ha' : 0 < ‖a‖ := zero_lt_one.trans ha
  have hs := hr.trans_lt hrs
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr ha') ((div_lt_one hs).mpr hrs)
  have hn' : n ≠ 0 := by
    rintro rfl
    exact (div_lt_one ha').mpr ha |>.not_gt (by simpa using hn)
  rw [div_pow, div_lt_div_iff₀ (pow_pos hs n) ha', one_mul] at hn
  obtain ⟨m, h₁, h₂⟩ := exists_mem_Ioc_zpow (pow_pos hs n) ha
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (e.symm (a ^ m)) (Nat.pos_of_ne_zero hn')
  have he : ‖e x‖ ^ n = ‖a‖ ^ m := by rw [← norm_pow, ← map_pow, hx, e.apply_symm_apply, norm_zpow]
  refine ⟨x, lt_of_pow_lt_pow_left₀ n (norm_nonneg _) ?_, ?_⟩
  · rw [he]
    rw [zpow_add_one₀ ha'.ne'] at h₂
    exact (mul_lt_mul_iff_left₀ ha').mp (hn.trans_le h₂)
  · exact lt_of_pow_lt_pow_left₀ n hs.le (he.trans_lt h₁)

variable {e : Pad p}

lemma triangle (a b c : ℂ) :
    ‖e (a - c)‖ ≤ max ‖e (a - b)‖ ‖e (b - c)‖ := by
  rw [← sub_add_sub_cancel a b c, map_add]
  exact IsUltrametricDist.norm_add_le_max ..

lemma swap (a b : ℂ) : ‖e (a - b)‖ = ‖e (b - a)‖ := by rw [map_sub, norm_sub_rev, map_sub]

private lemma norm_eval_le (Q : ℂ[X]) {x t : ℂ}
    (h : ∀ z ∈ Q.roots, ‖e (t - x)‖ ≤ ‖e (z - x)‖) :
    ‖e (Q.eval t)‖ ≤ ‖e (Q.eval x)‖ := by
  change nnnormHom (e (Q.eval t)) ≤ nnnormHom (e (Q.eval x))
  simp only [(IsAlgClosed.splits Q).eval_eq_prod_roots, map_mul, map_multiset_prod, Multiset.map_map]
  refine mul_le_mul_right (Multiset.prod_map_le_prod_map _ _ fun z hz => ?_) _
  change ‖e (t - z)‖ ≤ ‖e (x - z)‖
  exact (triangle t x z).trans (max_le ((h z hz).trans_eq (swap z x)) le_rfl)

lemma intermediate {ι : Type*} [Finite ι] (P : ι → ℂ[X]) {x y : ℂ}
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s)
    (hx : ∀ i, (P i).eval x = 0) (hy : ∃ i, s < ‖e ((P i).eval y)‖) :
    ∃ t, ‖e (t - x)‖ < ‖e (y - x)‖ ∧
      (∀ i, ‖e ((P i).eval t)‖ ≤ s) ∧ ∃ i, r < ‖e ((P i).eval t)‖ := by
  classical
  letI := Fintype.ofFinite ι
  obtain ⟨c, hc, hc'⟩ := norm_between e hr hrs
  let Q i := P i - C c
  let Z := Finset.univ.biUnion (fun i => (Q i).roots.toFinset)
  have hZ z : z ∈ Z ↔ ∃ i, z ∈ (Q i).roots := by simp [Z]
  have hall (t : ℂ) (ht : ∀ z ∈ Z, ‖e (t - x)‖ ≤ ‖e (z - x)‖) (i) :
      ‖e ((P i).eval t)‖ ≤ s := by
    have h := norm_eval_le (Q i) (fun z hz => ht z ((hZ z).mpr ⟨i, hz⟩))
    simp only [Q, eval_sub, eval_C, hx, zero_sub, map_neg, norm_neg] at h
    rw [← sub_add_cancel ((P i).eval t) c, map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      ((max_le h le_rfl).trans hc'.le)
  obtain ⟨i, hi⟩ := hy
  have : ∃ z ∈ Z, ‖e (z - x)‖ < ‖e (y - x)‖ := by
    by_contra! h
    exact hi.not_ge (hall y h i)
  obtain ⟨z, hz, hz'⟩ := this
  obtain ⟨t, ht, ht'⟩ := Finset.exists_min_image Z (fun z => ‖e (z - x)‖) ⟨z, hz⟩
  obtain ⟨j, hj⟩ := (hZ t).mp ht
  refine ⟨t, (ht' z hz).trans_lt hz', hall t ht', j, ?_⟩
  have h : (P j).eval t = c := by
    simpa [Q, IsRoot, sub_eq_zero] using (mem_roots'.mp hj).2
  rwa [h]

end SAV.Ram

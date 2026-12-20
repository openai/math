module

public import OAI.NumberTheory.RankCircuits.Analytic.HW.Lap

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HW

open DirSeries Window MeasureTheory Set Filter

/-- Bounded prime power readings. -/
structure Table where
  a : PP → ℝ
  bound : ∀ q, |a q| ≤ 2

namespace Table

variable (T : Table)

def coeff (q : PP) : ℂ := T.a q / q.k

lemma coeff_norm (q : PP) : ‖T.coeff q‖ ≤ 2 := by
  have hp : (1:ℝ) ≤ q.k := by exact_mod_cast q.k_pos
  simp [coeff]
  cash [T.bound q]

lemma coeff_diff (q : PP) : diff T.coeff q = (T.a q : ℂ) * (logp q.p : ℂ) := by
  unfold diff coeff PP.y
  change _ * ((q.k * logp q.p : ℝ) : ℂ) = _
  push_cast
  have hp : (q.k : ℂ) ≠ 0 := by exact_mod_cast q.k_pos.ne'
  field_simp

lemma coeff_abs {σ : ℝ} (h : 1 < σ) : Abs T.coeff σ :=
  abs_of_bound h 2 (by norm_num) T.coeff_norm

variable (S : Set Nat.Primes)

def lo : Table where
  a := {q : PP | q.p ∈ S ∧ q.k ≤ 2}.indicator T.a
  bound q := by unfold indicator; split; exact T.bound _; norm_num

def hi : Table where
  a := {q : PP | q.p ∈ S ∧ q.k ≤ 2}ᶜ.indicator T.a
  bound q := by unfold indicator; split; exact T.bound _; norm_num


lemma split (q : PP) : (T.lo S).a q + (T.hi S).a q = T.a q := by
  simp [lo, hi]

lemma hi_abs (hS : Sᶜ.Finite) : Abs (T.hi S).coeff (2/5) := by
  have hf : {q : PP | q.p ∈ Sᶜ ∧ q.k ≤ 2}.Finite :=
    hS.prod ((Set.finite_Iic 2).preimage (Subtype.val_injective (p := fun n : ℕ => 0 < n)).injOn)
  have h : Abs (T.hi univ).coeff (2/5) := by
    refine abs_of_power_bound 3 (by norm_num) (by norm_num) 2 (by norm_num) (fun q hq => ⟨?_, coeff_norm _ _⟩)
    have hnot : ¬ q.k ≤ 2 := fun h => hq (by simp [coeff, hi, h])
    exact_mod_cast Nat.lt_of_not_ge hnot
  unfold Abs at h ⊢
  refine h.congr_cofinite ?_
  refine hf.subset ?_
  intro q hq
  contrapose! hq
  by_cases hp : q.p ∈ S
  · simp [coeff, hi, indicator, hp]
  · have hk : ¬ q.k ≤ 2 := fun hk => hq ⟨hp,hk⟩
    simp [coeff, hi, indicator, hk, not_le.mp hk]

def tone (s : ℂ) : ℂ := total (diff T.coeff) (s+1/2)

lemma tone_abs {s : ℂ} (hs : 1/2 < s.re) : Abs (diff T.coeff) (s+1/2).re := by
  obtain ⟨u,hu,h⟩ := exists_between (show 1 < (s+1/2).re by simp; cash)
  exact (T.coeff_abs hu).diff h

lemma tone_split {s : ℂ} (hs : 1/2 < s.re) :
    (T.lo S).tone s + (T.hi S).tone s = T.tone s := by
  refine (((T.lo S).tone_abs hs).hasSum.add ((T.hi S).tone_abs hs).hasSum).unique ?_
  refine ((T.tone_abs hs).hasSum).congr_fun (fun q => ?_)
  simp only [term, coeff_diff, ← add_mul, ← Complex.ofReal_add, split]

lemma hi_tone_diff (hS : Sᶜ.Finite) {s : ℂ} (hs : 0 ≤ s.re) :
    DifferentiableAt ℂ (T.hi S).tone s := by
  have ha := (T.hi_abs S hS).diff (show (2:ℝ)/5 < 9/20 by norm_num)
  have h : 9/20 < (s+1/2).re := by simp; cash
  exact (ha.hasDerivAt h).differentiableAt.comp s (differentiableAt_id.add_const _)

end Table


def inc (i : PPIdx) : PP := (i.1, ⟨ppow i, by unfold ppow; split <;> decide⟩)

lemma inc_inj : Function.Injective inc := by
  rintro ⟨p,_|_⟩ ⟨q,_|_⟩ <;> simp [inc, ppow]

lemma inc_small (i : PPIdx) : (inc i).k ≤ 2 := by
  change ppow i ≤ 2
  unfold ppow; split <;> decide

lemma inc_exists (q : PP) (h : q.k ≤ 2) : ∃ i, inc i = q := by
  obtain h₁ | h₂ : q.k = 1 ∨ q.k = 2 := by have := q.k_pos; omega
  · exact ⟨(q.p,false), Prod.ext rfl (Subtype.ext h₁.symm)⟩
  · exact ⟨(q.p,true), Prod.ext rfl (Subtype.ext h₂.symm)⟩

namespace Table

variable (T : Table) (S : Set Nat.Primes) (f : PPIdx → ℝ)

def ampl (q : PP) : ℝ := T.a q * logp q.p * Real.exp (-q.y/2)

lemma ker_sum (hf : ∀ i : PPIdx, i.1 ∈ S → T.a (inc i) = f i) (x : ℝ) :
    HasSum (fun q => (T.lo S).ampl q * tent (x-q.y)) (kernel S f x) := by

  classical
  let s := (patch S x).image inc
  have he : kernel S f x = ∑ q ∈ s, (T.lo S).ampl q * tent (x-q.y) := by
    rw [Finset.sum_image inc_inj.injOn]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hp := ((mem_patch S).mp hi).1
    have hlo : (T.lo S).a (inc i) = f i :=
      (indicator_of_mem (show inc i ∈ {q : PP | q.p ∈ S ∧ q.k ≤ 2} from ⟨hp, inc_small i⟩) _).trans
        (hf i hp)
    rw [weight, ampl, hlo, show (inc i).y = shift i from rfl, show (inc i).p = i.1 from rfl]
    cash
  rw [he]
  refine hasSum_sum_of_ne_finset_zero (fun q h => ?_)
  by_cases hp : q.p ∈ S ∧ q.k ≤ 2
  · obtain ⟨i,rfl⟩ := inc_exists q hp.2
    rw [show (inc i).y = shift i from rfl, tent_eq_zero (not_lt.mp (fun he => h (Finset.mem_image_of_mem _
      (patch_mem_of_small S (q := i) hp.1 he)))), mul_zero]
  · have hlo : (T.lo S).a q = 0 :=
      indicator_of_notMem (show q ∉ {q : PP | q.p ∈ S ∧ q.k ≤ 2} from hp) _
    simp [ampl, hlo]


lemma ampl_term (s : ℂ) (q : PP) :
    (T.ampl q : ℂ) * Complex.exp (-s*q.y) = term (diff T.coeff) (s+1/2) q := by
  rw [ampl, term, coeff_diff]
  push_cast
  rw [mul_assoc, ← Complex.exp_add, show -(q.y : ℂ)/2 + -s*q.y = -(s+1/2)*q.y by ring]

lemma ker_lap (hf : ∀ i : PPIdx, i.1 ∈ S → T.a (inc i) = f i) {s : ℂ} (hs : 1/2 < s.re) :
    xlap (kernel S f) s = (T.lo S).tone s * moment s := by
  let L := T.lo S
  have hy (q : PP) : width < q.y := by
    change width < q.k * logp q.p
    cash [q.k_pos, half_le_logp q.p, width_lt_half]
  have hs0 : 0 < s.re := by cash
  let F (q : PP) (x : ℝ) := (L.ampl q : ℂ) * test (fun x => tent (x-q.y)) s x
  have he (x : ℝ) : test (kernel S f) s x = ∑' q, F q x := by
    unfold test
    rw [← (T.ker_sum S f hf x).tsum_eq, Complex.ofReal_tsum, ← tsum_mul_left]
    refine tsum_congr fun q => ?_
    simp only [F, L, test, Complex.ofReal_mul]
    ring

  have hi (q) : IntegrableOn (F q) (Ioi 0) := (tent_test_int hs0 _).const_mul _
  have hn : Summable fun q => ∫ x in Ioi 0, ‖F q x‖ := by
    refine ((L.tone_abs hs).sum.norm.mul_right (momentR s.re)).congr fun q => ?_
    simp_rw [F, norm_mul, integral_const_mul, tent_test_norm hs0 (hy q)]
    rw [← ampl_term, norm_mul, Complex.norm_exp, mul_assoc]
    simp
  unfold xlap
  simp_rw [he]
  refine (hasSum_integral_of_summable_integral_norm hi hn).unique
    (((L.tone_abs hs).hasSum.mul_right (moment s)).congr_fun (fun q => ?_))
  have hl := tent_lap hs0 (hy q)
  unfold xlap at hl
  unfold F
  rw [integral_const_mul, hl, ← mul_assoc, ampl_term]

end Table
end OAI.NumberTheory.RankCircuits.HW

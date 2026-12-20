module

public import OAI.NumberTheory.RankCircuits.Analytic.HW.Lap

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HW

open Window MeasureTheory Set Real

def cut (S : Set Nat.Primes) (x : ℝ) : Finset PPIdx :=
  ((finite_shift_le x).subset
    (show {i : PPIdx | i.1 ∈ S ∧ shift i ≤ x} ⊆ _ from fun _ hi => hi.2)).toFinset

variable (S : Set Nat.Primes)

lemma mem_cut {x : ℝ} {i : PPIdx} : i ∈ cut S x ↔ i.1 ∈ S ∧ shift i ≤ x :=
  Set.Finite.mem_toFinset _

lemma cut_sum {x y : ℝ} (h : x ≤ y) (a : PPIdx → ℝ) :
    ∑ i ∈ cut S x, a i = ∑ i ∈ cut S y, if shift i ≤ x then a i else 0 := by
  classical
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, mem_cut]
  exact ⟨fun ⟨hi,hl⟩ => ⟨⟨hi,hl.trans h⟩,hl⟩, fun ⟨⟨hi,_⟩,hl⟩ => ⟨hi,hl⟩⟩

def mass (x : ℝ) : ℝ := ∑ i ∈ cut S x, weight i
def raw (x : ℝ) : ℝ := ∑ i ∈ cut S x, logp i.1

lemma cut_mono {x y : ℝ} (h : x ≤ y) : cut S x ⊆ cut S y := by
  intro i hi
  rw [mem_cut] at *
  exact ⟨hi.1, hi.2.trans h⟩


lemma mass_mono : Monotone (mass S) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg (cut_mono S h) (fun i _ _ => (weight_pos i).le)

lemma raw_mono : Monotone (raw S) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg (cut_mono S h) (fun i _ _ => (logp_pos i.1).le)

lemma raw_all (x : ℝ) : raw univ x = PNT.W x + PNT.W (x/2) := by
  classical
  let u := (PNT.primesLE x) ×ˢ ({false} : Finset Bool)
  let v := (PNT.primesLE (x/2)) ×ˢ ({true} : Finset Bool)
  have e : cut univ x = u ∪ v := by
    ext ⟨p,b⟩
    cases b <;> simp [mem_cut, ppow, shift, u, v, PNT.logp, logp]
    exact (le_div_iff₀' (by norm_num)).symm
  have hd : Disjoint u v := Finset.disjoint_left.mpr fun i hi hj => by
    simp [u,v] at hi hj
    grind
  rw [raw, e, Finset.sum_union hd, PNT.W_eq_sum, PNT.W_eq_sum]
  simp [u,v,PNT.logp,logp]


lemma raw_gap (hS : Sᶜ.Finite) : ∃ B, 0 ≤ B ∧ ∀ x, |raw univ x - raw S x| ≤ B := by
  classical
  refine ⟨∑ i ∈ hS.toFinset ×ˢ Finset.univ, logp (i : PPIdx).1,
    Finset.sum_nonneg (fun i _ => (logp_pos _).le), fun x => ?_⟩
  have hsub : cut S x ⊆ cut univ x := fun i hi => by
    rw [mem_cut] at *
    exact ⟨trivial, hi.2⟩
  unfold raw
  rw [← Finset.sum_sdiff_eq_sub hsub, abs_of_nonneg (Finset.sum_nonneg (fun i _ => (logp_pos _).le))]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => (logp_pos _).le)
  intro i hi
  simp [mem_cut] at hi ⊢
  exact fun h => (hi.2 h).not_ge hi.1


lemma raw_est (hS : Sᶜ.Finite) (hp : PNT.Effective) :
    ∃ C, 0 < C ∧ ∀ x, 0 ≤ x → |raw S x - exp x| ≤ C * exp (x/2) * (1+x)^2 := by
  obtain ⟨A,hA,h⟩ := hp
  obtain ⟨B,hB,h'⟩ := raw_gap S hS
  refine ⟨2*A+1+B, by cash, fun x hx => ?_⟩
  have h1 := h' x
  rw [raw_all] at h1
  have he : |raw S x - exp x| ≤
      B + A*exp (x/2)*(1+x)^2 + (exp (x/2) + A*exp (x/2/2)*(1+x/2)^2) := by
    cash only [h1, h x hx, h (x/2) (by cash), exp_pos (x/2)]
  have h2 : A*exp (x/2/2)*(1+x/2)^2 ≤ A*exp (x/2)*(1+x)^2 := by
    gcongr <;> cash
  refine he.trans ?_
  have hex : 1 ≤ exp (x/2) := one_le_exp (by cash)
  have hsq : 1 ≤ (1+x)^2 := by cash
  cash only [h2, le_mul_of_one_le_right hB (one_le_mul_of_one_le_of_one_le hex hsq),
    le_mul_of_one_le_right (exp_pos (x/2)).le hsq]

private lemma int_weight (i : PPIdx) (x : ℝ) (hi : shift i ≤ x) :
    (∫ t in Ioc 0 x, (if shift i ≤ t then logp i.1 else 0) * (exp (-t/2)/2)) =
      weight i - logp i.1 * exp (-x/2) := by
  have he (t : ℝ) : (if shift i ≤ t then logp i.1 else 0) * (exp (-t/2)/2) =
      (Ici (shift i)).indicator (fun t => logp i.1 * (exp (-t/2)/2)) t := by
    simp [indicator, ite_mul]
  have hlo := width_pos.trans (width_lt_shift i)
  have hi' : Ioc 0 x ∩ Ici (shift i) = Icc (shift i) x := by
    ext t; exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hlo.trans_le h.1,h.2⟩,h.1⟩⟩
  simp_rw [he]
  rw [setIntegral_indicator measurableSet_Ici, hi', integral_Icc_eq_integral_Ioc,
    integral_const_mul, ← intervalIntegral.integral_of_le hi]
  have hd (t : ℝ) : HasDerivAt (fun y => -exp (-y/2)) (exp (-t/2)/2) t :=
    ((hasDerivAt_id' t).neg.div_const 2).exp.neg.congr_deriv (by cash)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  cash unfold [weight]

lemma mass_int (x : ℝ) :
    (∫ t in Ioc 0 x, raw S t * (exp (-t/2)/2)) =
      mass S x - raw S x * exp (-x/2) := by
  unfold raw mass
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  have he : ∀ t ∈ Ioc 0 x, (∑ i ∈ cut S t, logp i.1) * (exp (-t/2)/2) =
      ∑ i ∈ cut S x, (if shift i ≤ t then logp i.1 else 0) * (exp (-t/2)/2) := by
    intro t ht; rw [cut_sum S ht.2, Finset.sum_mul]
  rw [setIntegral_congr_fun measurableSet_Ioc he, integral_finsetSum]
  · exact Finset.sum_congr rfl (fun i hi => int_weight i x ((mem_cut S).mp hi).2)
  · intro i _
    have hmono : Monotone (fun t => if shift i ≤ t then logp i.1 else 0) := by
      intro t u h; dsimp; split_ifs <;> cash [logp_pos i.1]
    exact (hmono.intervalIntegrable.mul_continuousOn
      (g := fun t => exp (-t/2)/2) (by fun_prop)).1

lemma mass_est (hS : Sᶜ.Finite) (hp : PNT.Effective) :
    ∃ C, 0 < C ∧ ∀ x, |mass S x - 2*exp (x/2)| ≤ C * (1+max x 0)^3 := by
  obtain ⟨A,hA,h⟩ := raw_est S hS hp
  refine ⟨A+2, by cash, fun x => ?_⟩
  rcases le_total x 0 with hx|hx
  · have hc : cut S x = ∅ := Finset.eq_empty_of_forall_notMem
      (fun i hi => (width_pos.trans (width_lt_shift i)).not_ge (((mem_cut S).mp hi).2.trans hx))
    rw [mass, hc, Finset.sum_empty, max_eq_right hx]
    cash [exp_pos (x/2), exp_le_one_iff.mpr (show x/2 ≤ 0 by cash)]
  rw [max_eq_left hx]
  have hrt (t) (ht : 0 ≤ t) : |raw S t * exp (-t/2) - exp (t/2)| ≤ A*(1+t)^2 := by
    rw [neg_div, exp_neg, ← div_eq_mul_inv, div_sub' (exp_pos _).ne', abs_div,
      abs_of_pos (exp_pos _), div_le_iff₀ (exp_pos _), ← exp_add, add_halves]
    cash only [h t ht]
  have hd (t : ℝ) : HasDerivAt (fun t => exp (t/2)) (exp (t/2)/2) t :=
    ((hasDerivAt_id' t).div_const 2).exp.congr_deriv (by cash)
  have hc : Continuous (fun t => exp (t/2)/2) := by fun_prop
  have hn (t : ℝ) (ht : t ∈ Ioc 0 x) :
      ‖raw S t * (exp (-t/2)/2) - exp (t/2)/2‖ ≤ A*(1+x)^2 := by
    have hle : A*(1+t)^2 ≤ A*(1+x)^2 := by
      have := ht.1; gcongr; exact ht.2
    rw [Real.norm_eq_abs]
    cash only [hrt t ht.1.le, hle]
  have hi := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top hn
  rw [integral_sub (((raw_mono S).intervalIntegrable.mul_continuousOn (by fun_prop)).1)
      (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self),
    mass_int, ← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable 0 x),
    zero_div, exp_zero, Real.norm_eq_abs, volume_real_Ioc_of_le hx, sub_zero] at hi
  cash only [hi, hrt x hx, one_le_pow₀ (show 1 ≤ 1+x by cash) (n := 3)]


lemma patch_bound (hS : Sᶜ.Finite) (hp : PNT.Effective) :
    ∃ C, 0 < C ∧ ∀ d, ∑ q ∈ patch S d, weight q ≤ C * exp (d/2) := by
  obtain ⟨A,hA,h⟩ := mass_est S hS hp
  obtain ⟨B,hB,h'⟩ := sub_exp (f := fun t => mass S t - 2*exp (t/2))
    ⟨A, 3, hA, fun t ht => by simpa [max_eq_left ht] using h t⟩ (show (0:ℝ)<1/2 by cash)
  have hm (t) : mass S t ≤ (B+2)*exp (t/2) := by
    by_cases ht : 0 ≤ t
    · specialize h' t ht
      rw [one_div, inv_mul_eq_div] at h'
      cash only [h']
    have hc : cut S t = ∅ := Finset.eq_empty_of_forall_notMem
      (fun i hi => ht ((width_pos.trans (width_lt_shift i)).le.trans ((mem_cut S).mp hi).2))
    rw [mass,hc,Finset.sum_empty]
    positivity
  refine ⟨(B+2)*exp (1/2), by positivity, fun d => ?_⟩
  rw [mul_assoc, ← exp_add, ← add_div]
  refine le_trans ?_ (hm _)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => (weight_pos i).le)
  intro i hi
  obtain ⟨hp',hd⟩ := (mem_patch S).mp hi
  exact (mem_cut S).mpr ⟨hp', by cash only [hd]⟩


lemma ker_mass (x : ℝ) :
    kernel S (fun _ => 1) x =
      ∫ u in Ico 0 width, mass S (x+u) - mass S (x+u-width) := by
  rw [kernel_eq_sum _ _ _ (cut S (x+width)) (fun i hi => ((mem_cut S).mp hi).1)
    (fun i hi he => (mem_cut S).mpr ⟨hi, by cash⟩)]
  have h (u : ℝ) (hu : u ∈ Ico 0 width) : mass S (x+u) - mass S (x+u-width) =
      ∑ i ∈ cut S (x+width), slice x (shift i) (weight i) u := by
    unfold mass
    rw [cut_sum S (show x+u ≤ x+width by cash [hu.2]),
      cut_sum S (show x+u-width ≤ x+width by cash [hu.2,width_pos]),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold slice
    split_ifs <;> grind [width_pos]
  rw [setIntegral_congr_fun measurableSet_Ico h,
    integral_finsetSum _ (fun i _ => slice_integrable _ _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [slice_integral, smul_eq_mul]
  cash


private lemma pole_int (x : ℝ) :
    (∫ u in Ico 0 width, 2*exp ((x+u)/2) - 2*exp ((x+u-width)/2)) =
      tentMoment * exp (x/2) := by
  have hd (u : ℝ) : HasDerivAt (fun t => -2*exp (-(1/2)*t)) (exp (-(1/2)*u)) u :=
    (((hasDerivAt_id' u).const_mul _).exp.const_mul _).congr_deriv (by cash)
  have hb : boxR (-(1/2)) = 2 - 2*exp (-(1/2)*width) := by
    rw [boxR, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), mul_zero, exp_zero]
    cash
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le width_pos.le,
    tentMoment_eq, momentR, hb, boxR, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [show (x+u-width)/2=(x+u)/2+-(1/2)*width by cash,
    show (x+u)/2=x/2+(1/2)*u by cash, exp_add, exp_add, exp_add]
  cash


lemma z_poly (hS : Sᶜ.Finite) (hp : PNT.Effective) : polyBound (Z S) := by
  obtain ⟨A,hA,h⟩ := mass_est S hS hp
  refine ⟨16*A+|tentMoment|, 3, by positivity, fun x hx => ?_⟩
  have ht (t : ℝ) (ht : t ≤ x+width) : |mass S t - 2*exp (t/2)| ≤ 8*A*(1+x)^3 := by
    rw [show 8*A*(1+x)^3 = A*(2*(1+x))^3 by cash]
    refine (h t).trans ?_
    gcongr
    cash [width_lt_half]
  have hb (u : ℝ) (hu : u ∈ Ico 0 width) :
      ‖mass S (x+u) - mass S (x+u-width) -
        (2*exp ((x+u)/2)-2*exp ((x+u-width)/2))‖ ≤ 16*A*(1+x)^3 := by
    rw [Real.norm_eq_abs]
    cash only [ht (x+u) (by cash [hu.2]), ht (x+u-width) (by cash [hu.2,width_pos])]
  have hi := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ico_lt_top hb
  have hm : Monotone (fun u => mass S (x+u)) := fun a b h => mass_mono _ (by cash)
  have hm' : Monotone (fun u => mass S (x+u-width)) := fun a b h => mass_mono _ (by cash)
  rw [integral_sub, ← ker_mass, pole_int, Real.norm_eq_abs, volume_real_Ico_of_le width_pos.le,
    sub_zero] at hi

  · rw [Z, mul_add, ← sub_sub, add_mul]
    refine (abs_sub _ _).trans (add_le_add (hi.trans (mul_le_of_le_one_right (by positivity)
      (by cash [width_lt_half]))) ?_)
    rw [abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left ((exp_le_one_iff.mpr (by cash)).trans
      (one_le_pow₀ (by cash))) (abs_nonneg _)
  · exact ((hm.intervalIntegrable (a := -1) (b := width)).sub hm'.intervalIntegrable).1.mono_set
      (fun u hu => ⟨by cash [hu.1], hu.2.le⟩)
  · exact (by fun_prop : Continuous
      (fun u => 2*exp ((x+u)/2)-2*exp ((x+u-width)/2))).integrableOn_Icc.mono_set Ico_subset_Icc_self

end OAI.NumberTheory.RankCircuits.HW

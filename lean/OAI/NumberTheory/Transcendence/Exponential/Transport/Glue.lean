module

public import OAI.NumberTheory.Transcendence.Exponential.Transport.FastApprox
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Gluing polynomial approximation

If local fast approximation holds and coordinate hyperplanes
avoiding the compact set separate points, global fast approximation holds
on a neighborhood. We use compactness on the domain side, ruling out a
minimal compact failure by splitting into strict halves. The analytic
inputs are a coarse polynomial approximation to the step function (we
move a pole), and efficient amplification via majority.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport

open MvPolynomial Real Set Metric Filter
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm Topology

variable {ι : Type*}

namespace FastApprox

/-! ### Amplifying a mask -/


private theorem amplify (p : MvPolynomial ι ℂ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ u : ℝ, 1 ≤ u → ∃ q, PolyCost (B*u) q ∧
      (∀ x, ‖eval x p‖ ≤ exp (-8) → ‖eval x q‖ ≤ exp (-u)) ∧
      ∀ x, ‖1-eval x p‖ ≤ exp (-8) → ‖1-eval x q‖ ≤ exp (-u) := by
  obtain ⟨c,hc,hp⟩ := PolyCost.exists_cost p
  have hcp : 0 ≤ c := by linarith
  have hp' : PolyCost (c+1) (1-p) := (PolyCost.one.mono hcp).sub hp
  refine ⟨4*(c+3), by linarith, fun u hu => ?_⟩
  let n := ⌈u⌉₊
  let m := 2*n
  have mn : (m : ℝ) = 2*n := by simp [m]
  have mn' : (m : ℝ) ≤ 4*u := by
    rw [mn]; unfold n; linarith [Nat.ceil_lt_add_one (show 0 ≤ u by linarith)]
  let t (i : ℕ) := p^i * (1-p)^(m-i) * C (m.choose i : ℂ)
  let s := Finset.range (m+1)
  let r := s.filter (n ≤ ·)
  let l := s.filter (¬ n ≤ ·)
  have sum : r.sum t + l.sum t = 1 := by
    unfold r l
    rw [Finset.sum_filter_add_sum_filter_not]
    simp [s, ← add_pow]

  have card (a : Finset ℕ) (ha : a ⊆ s) : a.card ≤ exp m := by
    apply le_trans (Nat.cast_le.mpr (Finset.card_le_card ha))
    simpa [s] using add_one_le_exp m
  have choose (i) : ‖(m.choose i : ℂ)‖ ≤ exp m := by
    rw [Complex.norm_natCast, ← mul_one (m : ℝ), exp_nat_mul]
    apply le_trans (Nat.cast_le.mpr (Nat.choose_le_two_pow ..))
    push_cast
    gcongr
    linarith [add_one_le_exp 1]
  have cost : PolyCost (4*(c+3)*u) (r.sum t) := by
    have he : m * (c+2) + m ≤ 4*(c+3)*u := by
      linarith [mul_le_mul_of_nonneg_right mn' (by positivity : 0 ≤ c+3)]
    apply PolyCost.mono _ he
    apply PolyCost.sum (by positivity) (by positivity) (card r (Finset.filter_subset ..))
    intro i hi
    have im : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    have e : m * (c+2) = i*(c+1) + ↑(m-i)*(c+1) + m := by
      rw [Nat.cast_sub im]; ring
    rw [e]
    exact (((hp.mono (by linarith)).pow _).mul (hp'.pow _)).mul
      (PolyCost.const (by positivity) (choose i))

  have tail (w : Finset ℕ) (hw : w ⊆ s) (x) (a b : ℝ)
      (ha : ‖eval x p‖ ≤ exp a) (hb : ‖1-eval x p‖ ≤ exp b)
      (he : ∀ i ∈ w, i*a + (m-(i : ℝ))*b ≤ -6*n) :
      ‖eval x (w.sum t)‖ ≤ exp (-u) := by
    have term (i) (hi : i ∈ w) : ‖eval x (t i)‖ ≤ exp (-6*n+m) := by
      rw [exp_add]
      simp only [t, map_mul, map_pow, map_sub, map_one, eval_C, norm_mul, norm_pow]
      apply mul_le_mul _ (choose i) (by positivity) (by positivity)
      apply le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) ha _)
        (pow_le_pow_left₀ (by positivity) hb _) (by positivity) (by positivity))
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add,
        Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hw hi)))]
      exact exp_le_exp.mpr (he i hi)
    rw [map_sum]
    apply le_trans (norm_sum_le_of_le _ term)
    rw [Finset.sum_const, nsmul_eq_mul]
    apply le_trans (mul_le_mul_of_nonneg_right (card w hw) (by positivity))
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith [show u ≤ n from Nat.le_ceil u])

  have small (z : ℂ) (h : ‖z‖ ≤ exp (-8)) : ‖1-z‖ ≤ exp 1 :=
    (norm_sub_le ..).trans (by
      rw [norm_one]; linarith [add_one_le_exp 1, exp_le_one_iff.mpr (by norm_num : (-8:ℝ) ≤ 0)])
  refine ⟨_, cost, fun x hx => ?_, fun x hx => ?_⟩
  · apply tail r (Finset.filter_subset ..) x (-8) 1 hx (small _ hx)
    intro i hi
    have hi' : (n : ℝ) ≤ i := Nat.cast_le.mpr (Finset.mem_filter.mp hi).2
    linarith [show (0 : ℝ) ≤ n by positivity]
  · have he := congrArg (eval x) sum
    rw [map_add, map_one] at he
    rw [← he, add_sub_cancel_left]
    apply tail l (Finset.filter_subset ..) x 1 (-8) (by simpa using small _ hx) hx
    intro i hi
    have hi' : (i : ℝ) < n := Nat.cast_lt.mpr (lt_of_not_ge (Finset.mem_filter.mp hi).2)
    linarith [show (0 : ℝ) ≤ n by positivity]


variable {D : Type*} {z : D → ι → ℂ} {F : ℝ → Set (D → ℂ)}

private lemma glue {s t : Set D} (hs : FastApprox z F s) (ht : FastApprox z F t)
    {c : ℝ} (hc : 0 ≤ c) (hz : ∀ x ∈ s ∪ t, ∀ i, ‖z x i‖ ≤ exp c)
    {p : MvPolynomial ι ℂ} (h0 : ∀ x ∈ s, ‖eval (z x) p‖ ≤ exp (-8))
    (h1 : ∀ x ∈ t, ‖1-eval (z x) p‖ ≤ exp (-8)) :
    FastApprox z F (s ∪ t) := by
  obtain ⟨B,hB,hb⟩ := hs
  obtain ⟨D',hD,hd⟩ := ht
  obtain ⟨A,hA,ha⟩ := amplify p
  let d := max (2*B) (2*D')
  let m := (1+c)*(d+1) + 2
  have dB : 2*B ≤ d := le_max_left ..
  have dD : 2*D' ≤ d := le_max_right ..
  have d0 : 0 ≤ d := by linarith
  have m1 : 1 ≤ m := by
    unfold m; linarith [show 0 ≤ (1+c)*(d+1) by positivity]
  have Am := one_le_mul_of_one_le_of_one_le hA m1
  refine ⟨A*m+d+2, by linarith, fun r hr f hf u hu => ?_⟩
  have u1 : 1 ≤ u := hr.trans hu
  have u0 : 0 ≤ u := by linarith

  obtain ⟨g,hg,eg⟩ := hb r hr f hf (2*u) (by linarith)
  obtain ⟨h,hh,eh⟩ := hd r hr f hf (2*u) (by linarith)
  obtain ⟨q,hq,q0,q1⟩ := ha (m*u) (one_le_mul_of_one_le_of_one_le m1 u1)
  have cg : PolyCost (d*u) g := hg.mono (by rw [← mul_assoc, mul_comm B]; gcongr)
  have ch : PolyCost (d*u) h := hh.mono (by rw [← mul_assoc, mul_comm D']; gcongr)
  have diff : PolyCost ((d+1)*u) (h-g) := (ch.sub cg).mono (by linarith)
  refine ⟨g + q*(h-g), ?_, fun x hx => ?_⟩
  · have e : d*u ≤ A*(m*u) + (d+1)*u := by
      linarith [show 0 ≤ A*m*u by positivity]
    exact ((cg.mono e).add (hq.mul diff)).mono (by linarith)
  have aux (v w : ℂ) (hv : ‖v‖ ≤ exp (-(2*u))) (hw : ‖w‖ ≤ exp (-(m*u))) :
      ‖v + w * eval (z x) (h-g)‖ ≤ exp (-u) := by
    apply le_trans (norm_add_le ..)
    rw [norm_mul]
    apply le_trans (add_le_add hv (mul_le_mul hw (diff.eval_le hc (hz x hx))
      (by positivity) (by positivity)))
    rw [← exp_add, show -(m*u)+(1+c)*((d+1)*u) = -(2*u) by unfold m; ring]

    rw [← two_mul, show -u = u + -(2*u) by ring, exp_add]
    gcongr
    linarith [add_one_le_exp u]
  rw [map_add, map_mul]
  rcases hx with hx | hx
  · rw [add_sub_right_comm]
    exact aux _ _ (eg x hx) (q0 _ (h0 x hx))
  · rw [show eval (z x) g + eval (z x) q * eval (z x) (h-g) - f x =
        (eval (z x) h - f x) + (eval (z x) q-1)*eval (z x) (h-g) by rw [map_sub]; ring]
    apply aux _ _ (eh x hx)
    rw [norm_sub_rev]
    exact q1 _ (h1 x hx)

/-! ### Moving a pole -/


private lemma newton {e c : ℝ} (he : 0 < e) (he' : e ≤ 1/4)
    {x y z : ℂ} (hc : c ≤ ‖x‖)
    (hxy : dist x y ≤ e*c/2)
    (hz : ‖1-x*z‖ ≤ e) : ‖1-y*(z*(1+(1-y*z)))‖ ≤ e := by
  have hz' : ‖x‖ * ‖z‖ ≤ 2 := by
    rw [← norm_mul, ← sub_sub_cancel (1 : ℂ) (x*z)]
    exact (norm_sub_le ..).trans (by rw [norm_one]; linarith)
  have h : ‖1-y*z‖ ≤ 2*e := by
    rw [show 1-y*z = (1-x*z) + (x-y)*z by ring, two_mul]
    apply le_trans (norm_add_le ..)
    apply add_le_add hz
    rw [norm_mul, ← dist_eq_norm]
    apply le_trans (mul_le_mul_of_nonneg_right hxy (norm_nonneg _))
    rw [div_mul_eq_mul_div, mul_assoc]
    exact div_le_of_le_mul₀ (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans hz') he.le)
  rw [show 1-y*(z*(1+(1-y*z))) = (1-y*z)^2 by ring, norm_pow]
  exact (pow_le_pow_left₀ (by positivity) h _).trans (by nlinarith)

variable [TopologicalSpace D] {K : Set D}


private lemma invert (hK : IsCompact K)
    (p : ℝ → MvPolynomial ι ℂ)
    (hp0 : ∀ x ∈ K, eval (z x) (p 0) = 2)
    (hcont : ContinuousOn (Function.uncurry (fun t x => eval (z x) (p t))) (Icc 0 1 ×ˢ K))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, eval (z x) (p t) ≠ 0)
    {e : ℝ} (he : 0 < e) (he' : e ≤ 1/4) :
    ∃ q, ∀ x ∈ K, ‖1-eval (z x) (p 1) * eval (z x) q‖ ≤ e := by
  let P (t : ℝ) := ∃ q, ∀ x ∈ K, ‖1-eval (z x) (p t) * eval (z x) q‖ ≤ e
  have start : P 0 := by
    refine ⟨C (1/2), fun x hx => ?_⟩
    rw [hp0 x hx, eval_C]
    norm_num
    exact he.le
  obtain ⟨c,hc,hl⟩ := (isCompact_Icc.prod hK).exists_forall_le' hcont.norm
    (fun v hv => norm_pos_iff.mpr (hne _ hv.1 _ hv.2))
  have step (s t) (hs : s ∈ Icc (0 : ℝ) 1)
      (hd : ∀ x ∈ K, dist (eval (z x) (p s)) (eval (z x) (p t)) ≤ e*c/2) :
      P s → P t := by
    rintro ⟨q,hq⟩
    refine ⟨q*(1+(1-p t*q)), fun x hx => ?_⟩

    simp only [map_mul, map_add, map_one, map_sub]
    exact newton he he' (hl (s,x) ⟨hs,hx⟩) (hd x hx) (hq x hx)
  refine isPreconnected_Icc.induction₂' (fun s t => P s → P t) ?_
    (fun _ _ _ _ _ _ a b => b ∘ a) (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) start
  intro s hs
  obtain ⟨v,hv,hd⟩ := hK.mem_uniformity_of_prod hcont hs
    (Metric.uniformity_basis_dist.mem_of_mem (by positivity : 0 < e*c/2))
  filter_upwards [hv, self_mem_nhdsWithin] with t htv ht
  exact ⟨step _ _ hs (fun x hx => by rw [dist_comm]; exact (show _ < _ from hd t htv x hx).le),
    step _ _ ht (fun x hx => (show _ < _ from hd t htv x hx).le)⟩


/-! ### A coarse mask -/

private lemma norm_ineq (w : ℂ) :
    (w.re < 0 → ‖1+w‖ < ‖1-w‖) ∧ (0 < w.re → ‖1-w‖ < ‖1+w‖) := by
  constructor <;> intro h <;>
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp <;>
    simp [Complex.sq_norm, Complex.normSq_apply] <;> linarith

private lemma norm_ne (w : ℂ) (h : w.re ≠ 0) : ‖1+w‖ ≠ ‖1-w‖ :=
  h.lt_or_gt.elim (fun hw => ((norm_ineq w).1 hw).ne) (fun hw => ((norm_ineq w).2 hw).ne')

private lemma uniform_power (hK : IsCompact K)
    (f : D → ℂ) (hf : ContinuousOn f K) (hne : ∀ x ∈ K, (f x).re ≠ 0)
    {e : ℝ} (he : 0 < e) (he' : e ≤ 1) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ x ∈ K,
      min ‖1 + f x‖ ‖1 - f x‖ ^ n ≤ e * max ‖1 + f x‖ ‖1 - f x‖ ^ n := by
  let u x := ‖1 + f x‖
  let v x := ‖1 - f x‖
  let r x := min (u x) (v x) / max (u x) (v x)
  have lt (x) (hx : x ∈ K) : min (u x) (v x) < max (u x) (v x) :=
    min_lt_max.mpr (norm_ne _ (hne _ hx))

  have pos (x) (hx : x ∈ K) : 0 < max (u x) (v x) :=
    lt_of_le_of_lt (by unfold u v; positivity) (lt x hx)
  have cu : ContinuousOn u K := (continuousOn_const.add hf).norm
  have cv : ContinuousOn v K := (continuousOn_const.sub hf).norm
  have cr : ContinuousOn r K := (cu.inf cv).div (cu.sup cv) (fun x hx => (pos x hx).ne')
  rcases K.eq_empty_or_nonempty with heK | hneK
  · exact ⟨1, one_ne_zero, by simp [heK]⟩
  obtain ⟨a,ha,hm⟩ := hK.exists_isMaxOn hneK cr
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he
    (show r a < 1 from (div_lt_one (pos a ha)).mpr (lt a ha))
  refine ⟨n, ?_, fun x hx => ?_⟩
  · rintro rfl; simp only [pow_zero] at hn; linarith
  · rw [← div_le_iff₀ (pow_pos (pos x hx) n), ← div_pow]
    exact (pow_le_pow_left₀ (by positivity) (hm hx) _).trans hn.le


private lemma minor {e : ℝ} (he : 0 < e) (he' : e ≤ 1/4)
    {a b q : ℂ} (ha : ‖a‖ ≤ e * ‖b‖) (h : ‖1-(a+b)*q‖ ≤ e) :
    ‖a*q‖ ≤ 2*e ∧ ‖1-b*q‖ ≤ 3*e := by
  have hv : ‖a*q‖ ≤ e*‖b*q‖ := by
    rw [norm_mul,norm_mul, ← mul_assoc]
    gcongr
  have hw : ‖1-b*q‖ ≤ e + ‖a*q‖ := by
    rw [show 1-b*q = (1-(a+b)*q)+a*q by ring]
    exact (norm_add_le ..).trans (add_le_add h le_rfl)
  have hb : ‖b*q‖ ≤ 2 := by
    have ht := norm_sub_le (1 : ℂ) (1-b*q)
    rw [sub_sub_cancel,norm_one] at ht
    linarith [mul_le_mul_of_nonneg_right he' (norm_nonneg (b*q))]
  have : ‖a*q‖ ≤ 2*e := hv.trans (by rw [mul_comm]; gcongr)
  exact ⟨this, by linarith⟩

private theorem mask (hK : IsCompact K) (hz : ContinuousOn z K)
    (p : MvPolynomial ι ℂ) (hp : ∀ x ∈ K, (eval (z x) p).re ≠ 0) :
    ∃ g, ∀ x ∈ K,
      ((eval (z x) p).re < 0 → ‖eval (z x) g‖ < exp (-8)) ∧
      (0 < (eval (z x) p).re → ‖1-eval (z x) g‖ < exp (-8)) := by

  let f x := eval (z x) p
  have cf : ContinuousOn f K := p.continuous_eval.comp_continuousOn hz
  let e := exp (-8) / 4
  have he : 0 < e := by unfold e; positivity
  have he' : e ≤ 1/4 := by
    unfold e; gcongr; exact exp_le_one_iff.mpr (by norm_num)
  have he3 : 3*e < exp (-8) := by unfold e; linarith [exp_pos (-8)]
  obtain ⟨n,hn,hpow⟩ := uniform_power hK f cf hp he (by linarith)
  let P (t : ℝ) := (1+C (t:ℂ)*p)^n + (1-C (t:ℂ)*p)^n
  have P0 : ∀ x ∈ K, eval (z x) (P 0) = 2 := by intro; norm_num [P]
  have ne (t) (_ : t ∈ Icc (0 : ℝ) 1) (x) (hx : x ∈ K) : eval (z x) (P t) ≠ 0 := by
    by_cases ht : t = 0
    · rw [ht, P0 x hx]; norm_num
    have h : ((t : ℂ)*f x).re ≠ 0 := by simpa [ht] using hp x hx
    intro eq
    simp only [P, map_add, map_pow, map_sub, map_mul, map_one, eval_C,
      add_eq_zero_iff_eq_neg] at eq
    have eq' := congrArg norm eq
    rw [norm_pow, norm_neg, norm_pow] at eq'
    exact norm_ne _ h ((pow_left_strictMonoOn₀ hn).injOn
      (norm_nonneg _) (norm_nonneg _) eq')

  have cont : ContinuousOn (Function.uncurry (fun t x => eval (z x) (P t))) (Icc 0 1 ×ˢ K) := by
    have hc : ContinuousOn (fun v : ℝ × D => (v.1:ℂ)*f v.2) (Icc 0 1 ×ˢ K) :=
      (Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul (cf.comp continuousOn_snd (fun _ h => h.2))
    unfold Function.uncurry
    simp only [P, map_add, map_pow, map_sub, map_mul, map_one, eval_C]
    exact ((continuousOn_const.add hc).pow _).add ((continuousOn_const.sub hc).pow _)
  obtain ⟨q,hq⟩ := invert hK P P0 cont ne he he'
  refine ⟨(1+p)^n*q, fun x hx => ?_⟩
  have h : ‖1-((1+f x)^n+(1-f x)^n)*eval (z x) q‖ ≤ e := by
    simpa [P,f] using hq x hx
  rw [map_mul,map_pow,map_add,map_one]
  have pw := hpow x hx
  constructor
  · intro hn
    have hl := ((norm_ineq (f x)).1 hn).le
    rw [min_eq_left hl, max_eq_right hl, ← norm_pow, ← norm_pow] at pw
    exact (minor he he' pw h).1.trans_lt (by linarith)
  · intro hn
    have hl := ((norm_ineq (f x)).2 hn).le
    rw [min_eq_right hl, max_eq_left hl, ← norm_pow, ← norm_pow] at pw
    rw [add_comm ((1+f x)^n)] at h
    exact (minor he he' pw h).2.trans_lt he3


/-! ### Compact induction -/

variable [T2Space D]

lemma compact_induction (hK : IsCompact K) (P : Set D → Prop)
    (step : ∀ s, s ⊆ K → IsCompact s →
      (∀ t, t ⊂ s → IsCompact t → ∃ v ∈ 𝓝ˢ t, P v) →
      ∃ v ∈ 𝓝ˢ s, P v) :
    ∃ v ∈ 𝓝ˢ K, P v := by
  by_contra h
  let S := {s | s ⊆ K ∧ IsCompact s ∧ ¬∃ v ∈ 𝓝ˢ s, P v}
  have lb (c : Set (Set D)) (hc : c ⊆ S) (ch : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
      ∃ s ∈ S, ∀ t ∈ c, s ⊆ t := by
    have : Nonempty c := hne.to_subtype
    let s := ⋂ t : c, t.val
    have sub : ∀ t ∈ c, s ⊆ t := fun t ht => iInter_subset _ (⟨t,ht⟩ : c)
    obtain ⟨a,ha⟩ := hne
    have sk : s ⊆ K := (sub _ ha).trans (hc ha).1
    have cl (t : c) : IsClosed t.val := (hc t.property).2.1.isClosed
    refine ⟨s, ⟨sk, hK.of_isClosed_subset (isClosed_iInter cl) sk, ?_⟩, sub⟩
    rintro ⟨v,hv,hp⟩
    obtain ⟨u,hu,su,uv⟩ := mem_nhdsSet_iff_exists.mp hv

    have e : Disjoint (K \ u) s :=
      Set.disjoint_left.mpr fun _ hx hy => hx.2 (su hy)
    obtain ⟨t,ht⟩ := (hK.diff hu).elim_directed_family_closed _ cl e
      (show IsChain (· ≥ ·) c from ch.symm).directedOn.directed_val
    have tu : t.val ⊆ u := by
      intro x hx
      by_contra hxu
      exact Set.disjoint_left.mp ht ⟨(hc t.property).1 hx, hxu⟩ hx
    exact (hc t.property).2.2 ⟨_, mem_nhdsSet_iff_exists.mpr ⟨_,hu,tu,uv⟩,hp⟩
  obtain ⟨s,sk,⟨-,hs,bad⟩,mi⟩ := zorn_superset_nonempty S lb K ⟨by rfl,hK,h⟩
  apply bad
  apply step s sk hs
  intro t ts ht
  by_contra ht'
  exact ts.2 (mi (show t ∈ S from ⟨ts.1.trans sk,ht,ht'⟩) ts.1)


end FastApprox

variable {D : Type*}

/-- Real parts of polynomials separate points, avoiding zero. -/
def SplitCompact (z : D → ι → ℂ) (K : Set D) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ∃ p,
    (eval (z a) p).re < 0 ∧ 0 < (eval (z b) p).re ∧ ∀ x ∈ K, (eval (z x) p).re ≠ 0

namespace FastApprox

variable [Fintype ι] [TopologicalSpace D] [T2Space D]
  {z : D → ι → ℂ} {F : ℝ → Set (D → ℂ)} {K : Set D}

/-- Fast approximation near a split compact set from local approximation. -/
theorem near (hK : IsCompact K) (hsplit : SplitCompact z K)
    (hz : ∀ x ∈ K, ContinuousAt z x)
    (hl : ∀ x ∈ K, ∃ v ∈ 𝓝 x, FastApprox z F v) :
    ∃ v ∈ 𝓝ˢ K, FastApprox z F v := by
  have cz : ContinuousOn z K := fun x hx => (hz x hx).continuousWithinAt
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn cz
  let c := max B 0
  have hlt (x) (hx : x ∈ K) : ‖z x‖ < exp c :=
    ((hB x hx).trans (le_max_left B 0)).trans_lt (by linarith [add_one_le_exp c])
  apply compact_induction hK (FastApprox z F)
  intro s sk hs ih
  by_cases hsub : s.Subsingleton

  · rcases s.eq_empty_or_nonempty with he|⟨x,hx⟩
    · exact ⟨∅, by simp [he],empty⟩
    · obtain ⟨v,hv,hf⟩ := hl x (sk hx)
      exact ⟨v, mem_nhdsSet_iff_forall.mpr (fun y hy => hsub hx hy ▸ hv), hf⟩
  obtain ⟨a,ha,b,hb,hab⟩ := Set.not_subsingleton_iff.mp hsub
  obtain ⟨p,hpa,hpb,hp⟩ := hsplit a (sk ha) b (sk hb) hab
  obtain ⟨g,hg⟩ := mask hK cz p hp
  let r x := (eval (z x) p).re
  have cr : ContinuousOn r s :=
    (Complex.continuous_re.comp p.continuous_eval).comp_continuousOn (cz.mono sk)
  let t := s ∩ r ⁻¹' Iic 0
  let u := s ∩ r ⁻¹' Ici 0
  have ht : t ⊂ s := ⟨inter_subset_left, fun h => hpb.not_ge (h hb).2⟩
  have hu : u ⊂ s := ⟨inter_subset_left, fun h => hpa.not_ge (h ha).2⟩
  obtain ⟨v,hv,fv⟩ := ih t ht (hs.of_isClosed_subset
    (cr.preimage_isClosed_of_isClosed hs.isClosed isClosed_Iic) ht.1)
  obtain ⟨w,hw,fw⟩ := ih u hu (hs.of_isClosed_subset
    (cr.preimage_isClosed_of_isClosed hs.isClosed isClosed_Ici) hu.1)

  let V := v ∩ {x | ‖z x‖ < exp c ∧ ‖eval (z x) g‖ < exp (-8)}
  let W := w ∩ {x | ‖z x‖ < exp c ∧ ‖1-eval (z x) g‖ < exp (-8)}
  refine ⟨V ∪ W, mem_nhdsSet_iff_forall.mpr ?_, ?_⟩
  · intro x hx
    have xk := sk hx
    have hnorm := (hz x xk).norm.eventually (gt_mem_nhds (hlt x xk))
    have cg := g.continuous_eval.continuousAt.comp (hz x xk)
    rcases (hp x xk).lt_or_gt with h|h
    · apply mem_of_superset _ subset_union_left
      apply inter_mem (mem_nhdsSet_iff_forall.mp hv x ⟨hx,h.le⟩)
      exact hnorm.and (cg.norm.eventually (gt_mem_nhds ((hg x xk).1 h)))
    · apply mem_of_superset _ subset_union_right
      apply inter_mem (mem_nhdsSet_iff_forall.mp hw x ⟨hx,h.le⟩)
      exact hnorm.and ((continuousAt_const.sub cg).norm.eventually
        (gt_mem_nhds ((hg x xk).2 h)))
  · exact glue (fv.mono inter_subset_left) (fw.mono inter_subset_left)
      (show 0 ≤ c from le_max_right ..)
      (fun x hx i => (norm_le_pi_norm _ i).trans
        (hx.elim (fun h => h.2.1.le) (fun h => h.2.1.le)))
      (fun _ h => h.2.2.le) (fun _ h => h.2.2.le)

end FastApprox
end OAI.NumberTheory.Transcendence.Exponential.Transport

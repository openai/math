module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Orthog.Modes
public import OAI.NumberTheory.Langlands.PNT.Basic
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.URep.Class.Terms
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Sharp through-prime estimates

Paper 2, orthogonality of first traces.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Orthog

open PNT Filter URep
open scoped ComplexConjugate

variable {G : Type} [Group G] [TopologicalSpace G]
  {V : Type}

def rate (s : ℝ) : ℝ := (1+s)^2 * Real.exp (s/2)

lemma one_le_rate {s : ℝ} (hs : 0 ≤ s) : 1 ≤ rate s :=
  one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith)) (Real.one_le_exp (by positivity))

def pole (s t : ℝ) : ℂ := Complex.exp ((1 + Complex.I*t)*s) / (1 + Complex.I*t)

/-- The sharp prime law with time poles. -/
def Law (q : Size V) (X : Class (TimeGroup G)) (w : V → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s →
    ‖q.total w (Set.Iic s) - multSum X (pole s)‖ ≤ C * rate s

variable {q : Size V}
  {X Y : Class (TimeGroup G)} {w u : V → ℂ}

lemma Law.zero : Law q (0 : Class (TimeGroup G)) (fun _ ↦ 0) := by
  refine ⟨0, le_rfl, fun s _ ↦ ?_⟩
  simp [Size.total, multSum_zero]

lemma Law.add (hw : Law q X w) (hu : Law q Y u) :
    Law q (X + Y) (fun v ↦ w v + u v) := by
  obtain ⟨C, hC, hc⟩ := hw
  obtain ⟨D, hD, hd⟩ := hu
  refine ⟨C+D, add_nonneg hC hD, fun s hs ↦ ?_⟩
  simp_rw [Size.total, smul_add, Finset.sum_add_distrib, multSum_add,
    add_sub_add_comm, add_mul]
  exact (norm_add_le ..).trans (add_le_add (hc s hs) (hd s hs))

lemma Law.congr (hw : Law q X w) (h : w =ᶠ[cofinite] u) :
    Law q X u := by
  classical
  obtain ⟨C, hC, hc⟩ := hw
  have hf : {v | w v ≠ u v}.Finite := h
  let f (v : V) := ‖q.L v • u v - q.L v • w v‖
  let D := ∑ v ∈ hf.toFinset, f v
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨D+C, add_nonneg hD hC, fun s hs ↦ ?_⟩
  rw [← sub_add_sub_cancel _ (q.total w (Set.Iic s)), add_mul]
  refine (norm_add_le ..).trans (add_le_add ?_ (hc s hs))
  apply le_trans _ (le_mul_of_one_le_right hD (one_le_rate hs))
  rw [Size.total, Size.total, ← Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  let T := q.window (Set.Iic s)
  have eq : (∑ v ∈ T ∩ hf.toFinset, f v) = ∑ v ∈ T, f v := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro v hv hv'
    have he : w v = u v := by simpa [hv] using hv'
    simp [f, he]
  exact eq ▸ Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun _ _ _ ↦ norm_nonneg _)

/-! ## Partial summation -/

open MeasureTheory Real Set

variable (q w)

private lemma partial_mass (s : ℝ) :
    IntegrableOn (fun t ↦ exp (-t) • q.total w (Iic t)) (Ioc 0 s) ∧
    q.mass w (Iic s) = exp (-s) • q.total w (Iic s) +
      ∫ t in Ioc 0 s, exp (-t) • q.total w (Iic t) := by
  let a (v : V) := q.L v • w v
  let f (v : V) := (Ici (q.L v)).indicator fun t ↦ exp (-t) • a v
  let T := q.window (Iic s)
  have int (v : V) : IntegrableOn (f v) (Ioc 0 s) :=
    ((show Continuous (fun t ↦ exp (-t) • a v) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self).indicator measurableSet_Ici
  have eq : (fun t ↦ ∑ v ∈ T, f v t) =ᵐ[volume.restrict (Ioc 0 s)]
      (fun t ↦ exp (-t) • q.total w (Iic t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Size.total, Finset.smul_sum]
    have ht' : t ≤ s := ht.2
    have htT : q.window (Iic t) = T.filter (fun v ↦ q.L v ≤ t) := by
      ext v
      simp [T, q.mem_window bddAbove_Iic]
      exact fun hv ↦ le_trans hv ht'
    rw [htT, Finset.sum_filter]
    simp [f, Set.indicator, a]
  constructor
  · exact (integrable_finsetSum _ (fun v _ ↦ int v)).congr eq
  rw [← integral_congr_ae eq, integral_finsetSum _ (fun v _ ↦ int v), Size.total, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun v hv ↦ ?_)
  have hv' : q.L v ≤ s := (q.mem_window bddAbove_Iic).mp hv
  have setEq : Ioc 0 s ∩ Ici (q.L v) = Icc (q.L v) s :=
    Set.ext fun t ↦ ⟨fun h ↦ ⟨h.2,h.1.2⟩, fun h ↦ ⟨⟨(q.L_pos _).trans_le h.1,h.2⟩,h.1⟩⟩
  have fp (t : ℝ) : HasDerivAt (fun u ↦ -exp (-u)) (exp (-t)) t := by
    simpa using! (hasDerivAt_id' t).neg.exp.neg
  unfold f a
  rw [setIntegral_indicator measurableSet_Ici, setEq, integral_Icc_eq_integral_Ioc,
    integral_smul_const, ← intervalIntegral.integral_of_le hv',
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ fp t)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    ← add_smul]
  rw [smul_smul]
  congr 1
  rw [exp_neg (q.L v), q.exp_L]
  ring

variable {q w}

private def wave (t s : ℝ) : ℂ := Complex.exp (Complex.I*t*s) / (1 + Complex.I*t)

private lemma wave_cont (t : ℝ) : Continuous (wave t) := by
  unfold wave
  exact Continuous.div_const (by fun_prop) _

private lemma wave_pole (s t : ℝ) : exp (-s) • pole s t = wave t s := by
  rw [Complex.real_smul, Complex.ofReal_exp, pole, ← mul_div_assoc, ← Complex.exp_add, wave]
  push_cast
  congr 2
  ring

private lemma wave_bound (t : ℝ) :
    ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s →
      ‖wave t s + (∫ x in Ioc 0 s, wave t x) - (if t = 0 then (s : ℂ) else 0)‖ ≤ C := by
  by_cases ht : t = 0
  · subst t
    refine ⟨1, fun s hs ↦ ?_⟩
    rw [← intervalIntegral.integral_of_le hs]
    simp [wave]
  let z := Complex.I*t
  have hz : z ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast ht)
  have fp (s : ℝ) : HasDerivAt (fun x ↦ wave t x / z) (wave t s) s := by
    convert! ((((hasDerivAt_id' s).ofReal_comp.const_mul z).cexp).div_const
      (1+z)).div_const z using 1
    unfold wave
    push_cast
    rw [mul_one, div_right_comm, mul_div_cancel_right₀ _ hz]
  let c := 1 / ‖1+z‖
  have n (s : ℝ) : ‖wave t s‖ = c := by simp [wave, Complex.norm_exp, c, z]
  refine ⟨c + (c/‖z‖ + c/‖z‖), fun s hs ↦ ?_⟩
  rw [← intervalIntegral.integral_of_le hs, ite_eq_right ht, sub_zero,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ fp x)
      ((wave_cont t).intervalIntegrable _ _)]
  refine (norm_add_le ..).trans (add_le_add (n s).le ((norm_sub_le ..).trans ?_))
  rw [norm_div, norm_div, n, n]

variable (X)

private def main (s : ℝ) : ℂ := exp (-s) • multSum X (pole s)

private lemma main_eq : main X = fun s ↦ multSum X (fun t ↦ wave t s) := by
  ext1
  simp_rw [main, multSum, Finset.smul_sum, ← wave_pole, mul_smul_comm]

private lemma main_cont : Continuous (main X) := by
  rw [main_eq]
  exact continuous_finsetSum _ (fun t _ ↦ continuous_const.mul (wave_cont t))

private lemma main_bound :
    ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s →
      ‖main X s + (∫ x in Ioc 0 s, main X x) - X.timeMult 0 * s‖ ≤ C := by
  choose c hc using wave_bound
  let A := insert (0 : ℝ) (modes X)
  have hA : modes X ⊆ A := Finset.subset_insert ..
  refine ⟨∑ t ∈ A, X.timeMult t * c t, fun s hs ↦ ?_⟩
  have l : (X.timeMult 0 : ℂ) * s =
      ∑ t ∈ A, X.timeMult t * (if t = 0 then (s : ℂ) else 0) := by simp [A, mul_ite]
  simp_rw [main_eq, multSum_subset X _ hA]
  rw [l, integral_finsetSum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  · refine (norm_sum_le ..).trans (Finset.sum_le_sum fun t _ ↦ ?_)
    rw [integral_const_mul, ← mul_add, ← mul_sub, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hc t s hs) (by positivity)
  · exact fun t _ ↦ (continuous_const.mul (wave_cont t)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self

private lemma rate_bound (s : ℝ) (hs : 0 ≤ s) :
    exp (-s) * rate s ≤ 64 * exp (-s/4) := by
  have l : 1 + s ≤ 8 * exp (s/8) := by linarith [Real.add_one_le_exp (s/8)]
  calc
    exp (-s) * rate s ≤ exp (-s) * ((8 * exp (s/8))^2 * exp (s/2)) := by
      unfold rate
      gcongr
    _ = _ := by
      rw [show -s/4 = -s + s/8 + s/8 + s/2 by ring]
      simp_rw [Real.exp_add]
      ring

private lemma majorize (f : ℝ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ s : ℝ, 0 ≤ s → ‖f s‖ ≤ C * exp (-s/4)) (s : ℝ) (hs : 0 ≤ s) :
    ‖f s + ∫ x in Ioc 0 s, f x‖ ≤ C + C * 4 := by
  apply (norm_add_le ..).trans
  apply add_le_add
  · exact (h s hs).trans (mul_le_of_le_one_right hC
      (Real.exp_le_one_iff.mpr (by linarith)))
  rw [← intervalIntegral.integral_of_le hs]
  apply le_trans (b := ∫ x in 0..s, C * exp (-x/4))
  · exact intervalIntegral.norm_integral_le_of_norm_le hs
      (.of_forall fun x hx ↦ h x hx.1.le)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  have fp (x : ℝ) : HasDerivAt (fun y ↦ -4 * exp (-y/4)) (exp (-x/4)) x := by
    convert! ((hasDerivAt_id' x).neg.div_const 4).exp.const_mul (-4) using 1
    simp only [Pi.neg_apply]
    ring
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ fp x)
      (Continuous.intervalIntegrable (by fun_prop) _ _), neg_zero, zero_div, exp_zero]
  exact mul_le_mul_of_nonneg_left (by linarith [exp_pos (-s/4)]) hC

variable {X}

/-- Only the linear trend is needed for orthogonality. -/
theorem Law.mass (h : Law q X w) :
    ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s →
      ‖q.mass w (Iic s) - X.timeMult 0 * s‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hd⟩ := main_bound X
  let f (s : ℝ) := exp (-s) • q.total w (Iic s) - main X s
  have k (s : ℝ) (hs : 0 ≤ s) : ‖f s‖ ≤ C * 64 * exp (-s/4) := by
    unfold f main
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    apply le_trans (mul_le_mul_of_nonneg_left (h s hs) (exp_pos _).le)
    rw [mul_left_comm _ C, mul_assoc C 64]
    exact mul_le_mul_of_nonneg_left (rate_bound s hs) hC
  refine ⟨C*64 + C*64*4 + D, fun s hs ↦ ?_⟩
  have eq : q.mass w (Iic s) = (f s + ∫ x in Ioc 0 s, f x) +
      (main X s + ∫ x in Ioc 0 s, main X x) := by
    obtain ⟨i,e⟩ := partial_mass q w s
    unfold f
    rw [e, integral_sub i ((main_cont X).integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
    abel
  rw [eq, add_sub_assoc]
  exact (norm_add_le ..).trans (add_le_add (majorize f _ (by positivity) k s hs) (hd s hs))

/-! ## Orthogonality -/

def Sparse (q : Size V) (A : Set V) : Prop :=
  (fun s ↦ q.mass (A.indicator (fun _ ↦ (1 : ℝ))) (Iic s)) =o[atTop] (fun s : ℝ ↦ s)

variable {A : Set V}

private lemma mass_diff {B : ℝ} (hB : 0 < B) (hb : ∀ v, ‖w v - u v‖ ≤ B)
    (h : ∀ v, v ∉ A → w v = u v) (hA : Sparse q A) :
    ∀ᶠ s : ℝ in atTop, ‖q.mass w (Iic s) - q.mass u (Iic s)‖ ≤ s / 2 := by
  unfold Sparse at hA
  filter_upwards [hA.bound (show 0 < 1/(2*B) by positivity), eventually_ge_atTop 0] with s hs hs'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs'] at hs
  apply le_trans (b := q.mass (A.indicator fun _ ↦ (1 : ℝ)) (Iic s) * B)
  · unfold Size.mass
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun v _ ↦ ?_)
    have p : 0 ≤ q.L v / q.q v := div_nonneg (q.L_pos v).le (q.pos v).le
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg p]
    by_cases hv : v ∈ A
    · simpa [hv] using mul_le_mul_of_nonneg_left (hb v) p
    simp [hv, h v hv]
  apply le_trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hs) hB.le)
  exact le_of_eq (by field_simp)

private lemma agree_zero {B : ℝ} (hB : 0 < B) (hb : ∀ v, ‖w v - u v‖ ≤ B)
    (h : ∀ v, v ∉ A → w v = u v) (hA : Sparse q A)
    (hx : Law q X w) (hy : Law q Y u) : X.timeMult 0 = Y.timeMult 0 := by
  obtain ⟨C,hC⟩ := hx.mass
  obtain ⟨D,hD⟩ := hy.mass
  obtain ⟨s, ⟨e, es⟩, hs⟩ := (((mass_diff hB hb h hA).and
      (eventually_gt_atTop (2*(C+D)))).and (eventually_ge_atTop 0)).exists
  have upper : ‖((X.timeMult 0:ℂ) - Y.timeMult 0) * s‖ ≤ C + s/2 + D := by
    rw [sub_mul, ← sub_add_sub_cancel _ (q.mass u (Iic s)),
      ← sub_add_sub_cancel ((X.timeMult 0:ℂ) * s) (q.mass w (Iic s)) (q.mass u (Iic s))]
    refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add ?_ e)) (hD s hs))
    rw [norm_sub_rev]
    exact hC s hs
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs] at upper
  by_contra hd
  have n : 1 ≤ ‖((X.timeMult 0:ℂ) - Y.timeMult 0)‖ := by
    have : (1 : ℤ) ≤ |(X.timeMult 0:ℤ) - Y.timeMult 0| := by rw [abs_eq_max_neg]; omega
    exact_mod_cast this
  linarith [mul_le_mul_of_nonneg_right n hs]

variable {z : V → TimeGroup G}

def System (q : Size V) (z : V → TimeGroup G) : Prop :=
  ∀ X : Class (TimeGroup G), Law q X (X.char ∘ z)

/-- Sharp law for pairings on a cofinite set of primes. -/
theorem System.sharp (k : System q z) (X Y : Class (TimeGroup G)) {s : Set V}
    (hs : s ∈ cofinite) :
    Law q (X * Y.dual) (s.indicator (fun v ↦ X.char (z v) * conj (Y.char (z v)))) := by
  apply (k _).congr
  filter_upwards [hs] with v hv
  rw [indicator_of_mem hv, Function.comp_apply, Class.char_mul, Pi.mul_apply,
    Class.char_dual, Class.char_inv]

/-- Strong multiplicity one; the proof tests against each irreducible directly. -/
theorem System.unique (k : System q z) (hA : Sparse q A)
    (h : ∀ᶠ v in cofinite, v ∉ A → X.char (z v) = Y.char (z v)) : X = Y := by
  apply Class.mult_ext
  intro T
  let s := {v | v ∉ A → X.char (z v) = Y.char (z v)}
  have hs : s ∈ cofinite := h
  change T.val.homDim X = T.val.homDim Y
  rw [← zero_frequency, ← zero_frequency]
  apply agree_zero (by positivity : 0 < (X.dim : ℝ)*T.val.dim + Y.dim*T.val.dim + 1)
    _ _ hA (k.sharp X T.val hs) (k.sharp Y T.val hs)
  · intro v
    have b (U : Class (TimeGroup G)) :
        ‖s.indicator (fun i ↦ U.char (z i) * conj (T.val.char (z i))) v‖ ≤ U.dim * (T.val.dim : ℝ) := by
      by_cases hv : v ∈ s
      · rw [indicator_of_mem hv, norm_mul, Complex.norm_conj]
        exact mul_le_mul (U.norm_char_le _) (T.val.norm_char_le _) (norm_nonneg _) (by positivity)
      rw [indicator_of_notMem hv, norm_zero]
      positivity
    exact (norm_sub_le ..).trans ((add_le_add (b X) (b Y)).trans (le_add_of_nonneg_right zero_le_one))
  · intro v hv
    by_cases e : v ∈ s
    · rw [indicator_of_mem e, indicator_of_mem e, e hv]
    rw [indicator_of_notMem e, indicator_of_notMem e]

end OAI.NumberTheory.Langlands.FundamentalCurve.Orthog

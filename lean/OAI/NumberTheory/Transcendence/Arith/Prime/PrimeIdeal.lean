module

public import OAI.NumberTheory.Transcendence.Arith.Thesis.L
public import OAI.NumberTheory.Transcendence.Arith.Prime.Tauberian
public import OAI.NumberTheory.Transcendence.Arith.Place.Below
import OAI.NumberTheory.Transcendence.Arith.Prime.Summable
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

/-!
# Prime ideal theorem

Here in the form counting primes of degree 1. We need the Dedekind
zeta function (`Thesis.LTheory`) with simple pole. Use the classical
3-4-1 trick for nonvanishing on the edge. See `Tauberian` for the last
step to the natural mean.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Prime.PIT

open Filter
open scoped Topology Classical

universe u

variable (K : Type u) [Field K] [NumberField K]

@[expose] public def ones (p : Nat.Primes) : Finset (FinPlace K) :=
  (pPlaces K p.val).filter (fun v => v.f = 1)

namespace Analytic

def L : ℂ → ℂ := (1 : CFT.Hecke K).L ∅

variable {K}

def normReal (v : FinPlace K) : ℝ := v.asIdeal.absNorm

theorem norm_eq (v : FinPlace K) :
    normReal v = (v.resPrime.val : ℝ) ^ v.f := by
  rw [normReal, v.absNorm_eq, Nat.cast_pow]

theorem norm_two (v : FinPlace K) : 2 ≤ normReal v := by
  unfold normReal
  exact_mod_cast (show 2 ≤ v.asIdeal.absNorm from NumberField.HeightOneSpectrum.one_lt_absNorm v)

theorem norm_pos (v : FinPlace K) : 0 < normReal v :=
  lt_of_lt_of_le (by norm_num) (norm_two v)

def x (v : FinPlace K) (s : ℂ) := Complex.exp (-s * Real.log (normReal v))

def d (v : FinPlace K) (s : ℂ) := 1 + -x v s

theorem d_eq (v : FinPlace K) (s : ℂ) :
    d v s = (1 : CFT.Hecke K).eulerDen v s := by
  rw [CFT.Hecke.eulerDen, CFT.Hecke.euler_one, ← Complex.ofReal_natCast]
  change _ = 1 - _ * (normReal v : ℂ) ^ (-s)
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (norm_pos v).ne'),
    ← Complex.ofReal_log (norm_pos v).le, mul_comm _ (-s)]
  simp [d, x, sub_eq_add_neg]

theorem x_bound (v : FinPlace K) {s : ℂ} {r : ℝ} (h : r ≤ s.re) :
    ‖x v s‖ ≤ normReal v ^ (-r) := by
  rw [x, Complex.norm_exp, Real.rpow_def_of_pos (norm_pos v), Real.exp_le_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.neg_re]
  rw [mul_comm]
  gcongr
  exact Real.log_nonneg (by linarith [norm_two v])

theorem x_small (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖x v s‖ ≤ (normReal v)⁻¹ := by
  simpa [Real.rpow_neg (norm_pos v).le] using x_bound v hs

theorem d_bound (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    1/2 ≤ ‖d v s‖ := by
  have hx := (x_small v hs).trans (inv_anti₀ (by norm_num) (norm_two v))
  have h := norm_add_le (d v s) (x v s)
  rw [show d v s + x v s = 1 by simp [d], norm_one] at h
  linarith

theorem d_ne (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    d v s ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (d_bound v hs))

variable (K) in
theorem logDerivative [Thesis.LTheory.{u}] {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun v : FinPlace K => logDeriv (d v) s) (logDeriv (L K)⁻¹ s) := by
  obtain ⟨r, hr, hrs⟩ := exists_between hs
  let U := {z : ℂ | r < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hm : MultipliableLocallyUniformlyOn (d (K := K)) U :=
    Summable.multipliableLocallyUniformlyOn_one_add hU (FinPlace.summable_absNorm K hr)
      (Eventually.of_forall fun v z hz => by simpa [normReal] using x_bound v (le_of_lt hz))
      (fun _ => by unfold x; fun_prop)
  have hn (z : ℂ) (hz : z ∈ U) : L K z ≠ 0 :=
    CFT.Hecke.L_ne_zero _ _ (hr.trans hz)
  have h : HasProdLocallyUniformlyOn (d (K := K)) (L K)⁻¹ U := by
    apply TendstoLocallyUniformlyOn.congr_right hm.hasProdLocallyUniformlyOn
    intro z hz
    apply HasProd.tprod_eq
    have h' : HasProd (fun v : FinPlace K => (d v z)⁻¹) (L K z) := by
      simp_rw [d_eq]
      exact CFT.Hecke.L_empty_hasProd _ (hr.trans hz)
    refine (Tendsto.inv₀ h' (hn z hz)).congr fun t => ?_
    simp
  refine (Complex.logDeriv_tendsto hU hrs h
    (Eventually.of_forall fun t => by unfold d x; fun_prop)
    (inv_ne_zero (hn s hrs))).congr fun t => ?_
  exact logDeriv_fun_prod (f := d (K := K)) (fun v _ => d_ne v hs.le)
    (fun _ _ => by unfold d x; fun_prop)

/-! ### Higher powers -/

def main (v : FinPlace K) (s : ℂ) : ℂ :=
  if v.f = 1 then Real.log (normReal v) * x v s else 0

def error (v : FinPlace K) (s : ℂ) : ℂ :=
  Real.log (normReal v) * (x v s) ^ (if v.f = 1 then 2 else 1 : ℕ) / d v s

theorem diff (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    logDeriv (d v) s - error v s = main v s := by
  have hd : HasDerivAt (d v) (x v s * Real.log (normReal v)) s := by
    unfold d x
    simpa using (((((hasDerivAt_id' s).neg.mul_const
      (Real.log (normReal v) : ℂ)).cexp).neg).const_add 1)
  rw [logDeriv, Pi.div_apply, hd.deriv, error, main]
  split
  · field_simp [d_ne v hs]; unfold d; ring
  · ring

theorem error_cts (v : FinPlace K) :
    ContinuousOn (error v) {s | 1 ≤ s.re} := by
  unfold error
  exact .div (by unfold x; fun_prop) (by unfold d x; fun_prop) (fun _ => d_ne v)

def R (p : Nat.Primes) := 8 * (p.val : ℝ) ^ (-(3/2 : ℝ))

theorem R_sum : Summable R :=
  ((Real.summable_nat_rpow.mpr (by norm_num : -(3/2:ℝ) < -1)).subtype _).mul_left 8

theorem error_bound (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖error v s‖ ≤ R v.resPrime := by
  let j : ℕ := if v.f = 1 then 2 else 1
  have nh := norm_pos v
  have ph : 1 < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.one_lt
  rw [error, norm_div, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.log_nonneg (by linarith [norm_two v]))]
  calc
    _ ≤ normReal v ^ (1/4 : ℝ) / (1/4) * ((normReal v) ^ (-1 : ℝ)) ^ j / (1/2) := by
      gcongr
      · exact Real.log_le_rpow_div nh.le (by norm_num)
      · exact x_bound v hs
      · exact d_bound v hs
    _ = 8 * normReal v ^ (1/4 + -1 * (j : ℝ)) := by
      rw [Real.rpow_add nh, Real.rpow_mul_natCast nh.le]; ring
    _ ≤ R v.resPrime := by
      rw [norm_eq, ← Real.rpow_natCast_mul (by positivity), R]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ph.le ?_) (by norm_num)
      unfold j
      split
      · next h => rw [h]; norm_num
      · have : 2 ≤ (v.f : ℝ) := by exact_mod_cast (show 2 ≤ v.f by have := v.f_pos; omega)
        push_cast
        linarith

def fiberEquiv (K : Type u) [Field K] [NumberField K] :
    ((p : Nat.Primes) × ↥(pPlaces K p.val)) ≃ FinPlace K :=
  (Equiv.sigmaCongrRight fun _ => Equiv.subtypeEquivRight fun _ =>
    mem_pPlaces.trans Subtype.ext_iff.symm).trans (Equiv.sigmaFiberEquiv FinPlace.resPrime)

theorem fiberSum {f : FinPlace K → ℂ} {z} (h : HasSum f z) :
    HasSum (fun p : Nat.Primes => ∑ v ∈ pPlaces K p.val, f v) z := by
  refine ((fiberEquiv K).hasSum_iff.mpr h).sigma fun p => ?_
  rw [← Finset.sum_attach]
  exact hasSum_fintype _

variable (K)

theorem card_bound (p : Nat.Primes) :
    ((pPlaces K p.val).card : ℝ) ≤ Module.finrank ℚ K := by
  have : Fact p.val.Prime := ⟨p.prop⟩
  exact_mod_cast card_pPlaces_le K p.val

def term (p : Nat.Primes) (s : ℂ) := ∑ v ∈ pPlaces K p.val, error v s

theorem term_bound (p : Nat.Primes) (s : ℂ) (hs : 1 ≤ s.re) :
    ‖term K p s‖ ≤ Module.finrank ℚ K * R p := by
  refine (norm_sum_le_of_le _ (n := fun _ => R p) (fun v hv => ?_)).trans ?_
  · have he : v.resPrime = p := Subtype.ext (mem_pPlaces.mp hv)
    exact he ▸ error_bound v hs
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_bound K p) (by unfold R; positivity)

def E (s : ℂ) := ∑' p, term K p s

theorem E_cts : ContinuousOn (E K) {s | 1 ≤ s.re} :=
  continuousOn_tsum (fun _ => continuousOn_finsetSum _ (fun _ _ => error_cts _))
    (R_sum.mul_left _) (term_bound K)

def F (s : ℂ) := logDeriv (L K)⁻¹ s - E K s

def w (p : Nat.Primes) : ℝ := (ones K p).card

def summand (p : Nat.Primes) (s : ℂ) :=
  (w K p * Real.log p.val : ℝ) * Complex.exp (-s * Real.log p.val)

variable [Thesis.LTheory.{u}]

theorem F_sum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p => summand K p s) (F K s) := by
  have he : Summable (fun p => term K p s) :=
    (R_sum.mul_left _).of_norm_bounded (fun p => term_bound K p s hs.le)
  refine ((fiberSum (logDerivative K hs)).sub he.hasSum).congr_fun ?_
  intro p
  simp only [term, ← Finset.sum_sub_distrib, diff _ hs.le, main,
    ← Finset.sum_filter]
  rw [summand, w, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc,
    ones, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hv
  rw [x, norm_eq, mem_pPlaces.mp h1, h2, pow_one]

/-! ### Residues -/

omit [Thesis.LTheory.{u}] in
theorem expansion {f : ℂ → ℂ} {s : ℂ} (h : MeromorphicAt f s)
    {m : ℤ} (hm : meromorphicOrderAt f s = (m : WithTop ℤ)) :
    ∃ g : ℂ → ℂ, ContinuousAt g s ∧
      ∀ᶠ z in 𝓝[≠] s, logDeriv f z = m / (z-s) + g z := by
  obtain ⟨a, ha, hn, he⟩ := (meromorphicOrderAt_eq_int_iff h).mp hm
  change f =ᶠ[𝓝[≠] s] (fun z => (z-s) ^ m * a z) at he
  refine ⟨logDeriv a, (ha.deriv.div ha hn).continuousAt, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_eventually_nhdsWithin.2 he,
    ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (ha.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds]
    with z hz he hd hn
  have hz' : z - s ≠ 0 := sub_ne_zero.mpr hz
  have he' : f =ᶠ[𝓝 z] (fun t => (t-s)^m * a t) := by
    rwa [nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds hz)] at he
  rw [logDeriv_apply, he'.deriv_eq, he'.self_of_nhds, ← logDeriv_apply,
    logDeriv_fun_mul (f := fun t => (t-s)^m) z (zpow_ne_zero _ hz') hn _ hd.differentiableAt,
    logDeriv_fun_zpow (by fun_prop)]
  · simp [logDeriv_apply, div_eq_mul_inv]
  · fun_prop (disch := exact Or.inl hz')

theorem order_one : meromorphicOrderAt (L K) 1 = ((-1 : ℤ) : WithTop ℤ) := by
  simpa [L] using (1 : CFT.Hecke K).L_order_one ∅

def res (s : ℂ) : ℤ := -(meromorphicOrderAt (L K) s).untop₀

theorem res_one : res K 1 = 1 := by simp [res, order_one]

theorem order_eq (s : ℂ) :
    meromorphicOrderAt (L K) s = ((-res K s : ℤ) : WithTop ℤ) := by
  rw [res, neg_neg, WithTop.coe_untop₀_of_ne_top]
  have hm : MeromorphicOn (L K) Set.univ := CFT.Hecke.L_meromorphicOn _ _
  exact hm.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (Set.mem_univ 1) (Set.mem_univ s) (by rw [order_one]; simp)

theorem res_nonpos {s} (h : s ≠ 1) : res K s ≤ 0 := by
  have ha : AnalyticAt ℂ (L K) s := CFT.Hecke.L_analyticAt _ _ (fun _ => h)
  have hp := ha.meromorphicOrderAt_nonneg
  rw [order_eq, ← WithTop.coe_zero, WithTop.coe_le_coe, neg_nonneg] at hp
  exact hp

theorem pole (s : ℂ) :
    ∃ g : ℂ → ℂ, ContinuousAt g s ∧
      ∀ᶠ z in 𝓝[≠] s, logDeriv (L K)⁻¹ z = res K s / (z-s) + g z := by
  have hm : MeromorphicAt (L K) s := CFT.Hecke.L_meromorphicAt _ _ _
  refine expansion hm.inv ?_
  rw [meromorphicOrderAt_inv, order_eq]
  simp

theorem limit {s : ℂ} (hs : 1 ≤ s.re) :
    Tendsto (fun r : ℝ => r * (F K (s+r)).re) (𝓝[>] 0) (𝓝 (res K s)) := by
  obtain ⟨g, hg, he⟩ := pole K s
  have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hz := ht.const_add s
  rw [add_zero] at hz
  have hw := tendsto_nhdsWithin_iff.mpr ⟨hz, show ∀ᶠ r : ℝ in 𝓝[>] 0, s + r ∈ ({s} : Set ℂ)ᶜ from by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simpa using hr.ne'⟩
  have hE := (E_cts K s hs).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hz, by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact show 1 ≤ (s + r).re by simp; linarith⟩)
  have hl := (Complex.continuous_re.tendsto _).comp
    ((ht.mul ((hg.tendsto.comp hz).sub hE)).const_add (res K s : ℂ))
  rw [zero_mul, add_zero, Complex.intCast_re] at hl
  apply hl.congr'
  filter_upwards [hw.eventually he, self_mem_nhdsWithin] with r hr (hp : 0 < r)
  simp only [Function.comp_apply, F, hr, add_sub_cancel_left]
  rw [← Complex.re_ofReal_mul]
  congr 1
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp
  ring

/-! ### Nonvanishing -/

theorem combo {s : ℂ} (hs : s.re = 1) {r : ℝ} (hr : 0 < r) :
    0 ≤ 3 * (F K (1+r)).re + 4 * (F K (s+r)).re + (F K ((2*s-1)+r)).re := by
  let h (t : ℂ) (ht : t.re = 1) := Complex.hasSum_re (F_sum K
    (show 1 < (t+r).re by simpa [ht] using hr))
  refine HasSum.nonneg ?_ (((h 1 rfl).mul_left 3).add ((h s hs).mul_left 4) |>.add
    (h (2*s-1) (by simp [hs]; norm_num)))
  intro p
  have hw : 0 ≤ w K p := by unfold w; positivity
  have hp : 0 ≤ Real.log p.val := Real.log_nonneg (by exact_mod_cast p.property.one_lt.le)
  have hs' : 0 ≤ w K p * Real.log p.val * Real.exp (-((1+r)*Real.log p.val)) *
      (2 * (1 + Real.cos (s.im * Real.log p.val)) ^ 2) := by positivity
  simp only [summand]
  generalize Real.log (p.val : ℝ) = x at hs' ⊢
  simp [Complex.exp_re, hs]
  rw [mul_assoc 2, Real.cos_two_mul]
  refine hs'.trans_eq ?_
  ring_nf

theorem edge {s : ℂ} (hs : s.re = 1) (hn : s ≠ 1) :
    res K s = 0 := by
  have ht : 1 ≤ (2*s-1).re := by norm_num [hs]
  have hp : (0 : ℝ) ≤ 3 * res K 1 + 4 * res K s + res K (2*s-1) := by
    refine ge_of_tendsto (((limit K le_rfl).const_mul 3).add
      ((limit K hs.ge).const_mul 4) |>.add (limit K ht)) ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    refine (mul_nonneg hr.le (combo K hs hr)).trans_eq ?_
    ring
  rw [res_one] at hp
  norm_cast at hp
  have ht' : 2*s-1 ≠ 1 := fun he => hn (by linear_combination he / 2)
  have := res_nonpos K hn
  have := res_nonpos K ht'
  omega

theorem nonvanishing {s : ℂ} (hs : 1 ≤ s.re) (hn : s ≠ 1) :
    L K s ≠ 0 := by
  rcases hs.lt_or_eq with hs|hs
  · exact CFT.Hecke.L_ne_zero _ _ hs
  have hm : MeromorphicNFAt (L K) s := CFT.Hecke.L_meromorphicNFAt _ _ _
  apply hm.meromorphicOrderAt_eq_zero_iff.mp
  simp [order_eq, edge K hs.symm hn]

theorem boundary : Boundary (w K) := by
  obtain ⟨g, hg, he⟩ := pole K 1
  let f (s : ℂ) := logDeriv (L K)⁻¹ s - 1/(s-1)
  let G (s : ℂ) := if s = 1 then g s else f s
  have hc (s : ℂ) (hs : 1 ≤ s.re) : ContinuousAt G s := by
    by_cases hn : s = 1
    · subst s
      apply hg.congr
      rw [eventually_nhdsWithin_iff] at he
      filter_upwards [he] with z hz
      unfold G
      split
      · rfl
      · next h => simp [f, hz h, res_one]
    have ha : AnalyticAt ℂ (L K) s := CFT.Hecke.L_analyticAt _ _ (fun _ => hn)
    have h := nonvanishing K hs hn
    have hi := ha.inv h
    have hf : ContinuousAt f s :=
      ((hi.deriv.div hi (inv_ne_zero h)).continuousAt).sub
        (continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hn))
    apply hf.congr
    filter_upwards [eventually_ne_nhds hn] with z hz
    simp [G, hz]
  refine ⟨fun s => G s - E K s, ContinuousOn.sub
    (fun _ hs => (hc _ hs).continuousWithinAt) (E_cts K), ?_⟩
  intro s hs
  have hn : s ≠ 1 := by rintro rfl; simp at hs
  rw [show G s - E K s + 1/(s-1) = F K s by
    simp only [F, G, ite_eq_right hn, f]; ring]
  exact F_sum K hs

end Analytic

/-- Prime ideal theorem (degree-one form). -/
public theorem hasMean_ones [Thesis.LTheory.{u}] :
    HasMean (fun p => ((ones K p).card : ℝ)) 1 :=
  (Analytic.boundary K).hasMean (fun _ => Nat.cast_nonneg _)
    (fun p => le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (Analytic.card_bound K p))

end OAI.NumberTheory.Transcendence.Arith.Prime.PIT

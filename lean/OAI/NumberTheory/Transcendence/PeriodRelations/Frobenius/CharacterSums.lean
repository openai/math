module

public import OAI.NumberTheory.Transcendence.Arith.Prime.PrimeIdeal
-- Use private lemmas in extending PIT.Analytic.
import all OAI.NumberTheory.Transcendence.Arith.Prime.PrimeIdeal
import OAI.NumberTheory.Transcendence.Arith.CFT.HeckeFinite

/-!
# Character sums at primes

Extends `OAI.NumberTheory.Transcendence.Arith.Prime.PIT.Analytic` from trivial to
all finite order Hecke characters. We show `Boundary` (of `PIT.Tauberian`)
for any prime coefficient function built, outside a finite set, as a linear
combination of character sums with total trivial-character coefficient 1.
The key of course is that nontrivial characters have nonvanishing L on
the 1-line. We adapt `Analytic`'s proof code throughout.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums

open Arith Filter
open Arith.Prime.PIT
open Arith.Prime.PIT.Analytic (normReal norm_eq norm_two norm_pos R R_sum card_bound
  fiberSum expansion)
open scoped Classical Topology

universe u

variable {K : Type u} [Field K] [NumberField K]

@[expose] public def weight (χ : CFT.Hecke K) (p : Nat.Primes) : ℂ :=
  ∑ v ∈ ones K p, (χ.euler v : ℂ)

def summand (w : Nat.Primes → ℂ) (p : Nat.Primes) (s : ℂ) :=
  w p * Real.log p.val * Complex.exp (-s * Real.log p.val)

def BoundaryAt (w : Nat.Primes → ℂ) (a : ℂ) : Prop :=
  ∃ f, ContinuousOn f {s : ℂ | 1 ≤ s.re} ∧ ∀ s : ℂ, 1 < s.re →
    HasSum (fun p => summand w p s) (f s + a / (s-1))

variable (χ : CFT.Hecke K)

def L := χ.L ∅

def x (v : FinPlace K) (s : ℂ) :=
  (χ.euler v : ℂ) * Complex.exp (-s * Real.log (normReal v))

def d (v : FinPlace K) (s : ℂ) := 1 + -x χ v s

theorem d_eq (v : FinPlace K) (s : ℂ) :
    d χ v s = χ.eulerDen v s := by
  rw [CFT.Hecke.eulerDen, ← Complex.ofReal_natCast]
  change _ = 1 - _ * (normReal v : ℂ) ^ (-s)
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (norm_pos v).ne'),
    ← Complex.ofReal_log (norm_pos v).le, mul_comm _ (-s)]
  simp [d, x, sub_eq_add_neg]

theorem x_bound (v : FinPlace K) {s : ℂ} {r : ℝ} (h : r ≤ s.re) :
    ‖x χ v s‖ ≤ normReal v ^ (-r) := by
  rw [x, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_euler_le v)).trans
    (Analytic.x_bound v h)

theorem x_small (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖x χ v s‖ ≤ (normReal v)⁻¹ := by
  simpa [Real.rpow_neg (norm_pos v).le] using x_bound χ v hs

theorem d_bound (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    1/2 ≤ ‖d χ v s‖ := by
  have hx := (x_small χ v hs).trans (inv_anti₀ (by norm_num) (norm_two v))
  have h := norm_add_le (d χ v s) (x χ v s)
  rw [show d χ v s + x χ v s = 1 by simp [d], norm_one] at h
  linarith

theorem d_ne (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    d χ v s ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (d_bound χ v hs))

theorem logDerivative [Thesis.LTheory.{u}] {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun v : FinPlace K => logDeriv (d χ v) s) (logDeriv (L χ)⁻¹ s) := by
  obtain ⟨r, hr, hrs⟩ := exists_between hs
  let U := {z : ℂ | r < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hm : MultipliableLocallyUniformlyOn (d χ) U :=
    Summable.multipliableLocallyUniformlyOn_one_add hU (FinPlace.summable_absNorm K hr)
      (Eventually.of_forall fun v z hz => by simpa [normReal] using x_bound χ v (le_of_lt hz))
      (fun _ => by unfold x; fun_prop)
  have hn (z : ℂ) (hz : z ∈ U) : L χ z ≠ 0 :=
    CFT.Hecke.L_ne_zero _ _ (hr.trans hz)
  have h : HasProdLocallyUniformlyOn (d χ) (L χ)⁻¹ U := by
    apply TendstoLocallyUniformlyOn.congr_right hm.hasProdLocallyUniformlyOn
    intro z hz
    apply HasProd.tprod_eq
    have h' : HasProd (fun v : FinPlace K => (d χ v z)⁻¹) (L χ z) := by
      simp_rw [d_eq]
      exact CFT.Hecke.L_empty_hasProd _ (hr.trans hz)
    refine (Tendsto.inv₀ h' (hn z hz)).congr fun t => ?_
    simp
  refine (Complex.logDeriv_tendsto hU hrs h
    (Eventually.of_forall fun t => by unfold d x; fun_prop)
    (inv_ne_zero (hn s hrs))).congr fun t => ?_
  exact logDeriv_fun_prod (f := d χ) (fun v _ => d_ne χ v hs.le)
    (fun _ _ => by unfold d x; fun_prop)

/-! ### Higher powers -/

def main (v : FinPlace K) (s : ℂ) : ℂ :=
  if v.f = 1 then Real.log (normReal v) * x χ v s else 0

def error (v : FinPlace K) (s : ℂ) : ℂ :=
  Real.log (normReal v) * (x χ v s) ^ (if v.f = 1 then 2 else 1 : ℕ) / d χ v s

theorem diff (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    logDeriv (d χ v) s - error χ v s = main χ v s := by
  have hd : HasDerivAt (d χ v) (x χ v s * Real.log (normReal v)) s := by
    unfold d x
    simpa [mul_assoc] using
      ((((((hasDerivAt_id' s).neg.mul_const (Real.log (normReal v) : ℂ)).cexp).const_mul
        (χ.euler v : ℂ)).neg).const_add 1)
  rw [logDeriv, Pi.div_apply, hd.deriv, error, main]
  split
  · field_simp [d_ne χ v hs]; unfold d; ring
  · ring

theorem error_cts (v : FinPlace K) :
    ContinuousOn (error χ v) {s | 1 ≤ s.re} := by
  unfold error
  exact .div (by unfold x; fun_prop) (by unfold d x; fun_prop) (fun _ => d_ne χ v)

theorem error_bound (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖error χ v s‖ ≤ R v.resPrime := by
  let j : ℕ := if v.f = 1 then 2 else 1
  have nh := norm_pos v
  have ph : 1 < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.one_lt
  rw [error, norm_div, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.log_nonneg (by linarith [norm_two v]))]
  calc
    _ ≤ normReal v ^ (1/4 : ℝ) / (1/4) * ((normReal v) ^ (-1 : ℝ)) ^ j / (1/2) := by
      gcongr
      · exact Real.log_le_rpow_div nh.le (by norm_num)
      · exact x_bound χ v hs
      · exact d_bound χ v hs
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

def term (p : Nat.Primes) (s : ℂ) := ∑ v ∈ pPlaces K p.val, error χ v s

theorem term_bound (p : Nat.Primes) (s : ℂ) (hs : 1 ≤ s.re) :
    ‖term χ p s‖ ≤ Module.finrank ℚ K * R p := by
  refine (norm_sum_le_of_le _ (n := fun _ => R p) (fun v hv => ?_)).trans ?_
  · have he : v.resPrime = p := Subtype.ext (mem_pPlaces.mp hv)
    exact he ▸ error_bound χ v hs
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_bound K p) (by unfold R; positivity)

def E (s : ℂ) := ∑' p, term χ p s

theorem E_cts : ContinuousOn (E χ) {s | 1 ≤ s.re} :=
  continuousOn_tsum (fun _ => continuousOn_finsetSum _ (fun _ _ => error_cts χ _))
    (R_sum.mul_left _) (term_bound χ)

def F (s : ℂ) := logDeriv (L χ)⁻¹ s - E χ s

variable [Thesis.LTheory.{u}]

theorem F_sum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p => summand (weight χ) p s) (F χ s) := by
  have he : Summable (fun p => term χ p s) :=
    (R_sum.mul_left _).of_norm_bounded (fun p => term_bound χ p s hs.le)
  refine ((fiberSum (logDerivative χ hs)).sub he.hasSum).congr_fun ?_
  intro p
  simp only [term, ← Finset.sum_sub_distrib, diff χ _ hs.le, main,
    ← Finset.sum_filter]
  rw [summand, weight, ones, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hv
  rw [x, norm_eq, mem_pPlaces.mp h1, h2, pow_one]
  ring

/-! ### Residues -/

theorem order_one : meromorphicOrderAt (L χ) 1 =
    if χ = 1 then ((-1 : ℤ) : WithTop ℤ) else 0 := by
  simpa [L] using χ.L_order_one ∅

def res (s : ℂ) : ℤ := -(meromorphicOrderAt (L χ) s).untop₀

theorem res_one : res χ 1 = if χ = 1 then 1 else 0 := by
  simp only [res, order_one]; split <;> simp

theorem order_eq (s : ℂ) :
    meromorphicOrderAt (L χ) s = ((-res χ s : ℤ) : WithTop ℤ) := by
  rw [res, neg_neg, WithTop.coe_untop₀_of_ne_top]
  have hm : MeromorphicOn (L χ) Set.univ := CFT.Hecke.L_meromorphicOn _ _
  exact hm.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (Set.mem_univ 1) (Set.mem_univ s) (by rw [order_one]; split <;> simp)

theorem res_nonpos {s} (h : s ≠ 1) : res χ s ≤ 0 := by
  have ha : AnalyticAt ℂ (L χ) s := CFT.Hecke.L_analyticAt _ _ (fun _ => h)
  have hp := ha.meromorphicOrderAt_nonneg
  rw [order_eq, ← WithTop.coe_zero, WithTop.coe_le_coe, neg_nonneg] at hp
  exact hp

theorem pole (s : ℂ) :
    ∃ g : ℂ → ℂ, ContinuousAt g s ∧
      ∀ᶠ z in 𝓝[≠] s, logDeriv (L χ)⁻¹ z = res χ s / (z-s) + g z := by
  have hm : MeromorphicAt (L χ) s := CFT.Hecke.L_meromorphicAt _ _ _
  refine expansion hm.inv ?_
  rw [meromorphicOrderAt_inv, order_eq]
  simp

theorem limit {s : ℂ} (hs : 1 ≤ s.re) :
    Tendsto (fun r : ℝ => r * (F χ (s+r)).re) (𝓝[>] 0) (𝓝 (res χ s)) := by
  obtain ⟨g, hg, he⟩ := pole χ s
  have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hz := ht.const_add s
  rw [add_zero] at hz
  have hw := tendsto_nhdsWithin_iff.mpr ⟨hz, show ∀ᶠ r : ℝ in 𝓝[>] 0, s + r ∈ ({s} : Set ℂ)ᶜ from by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simpa using hr.ne'⟩
  have hE := (E_cts χ s hs).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hz, by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact show 1 ≤ (s + r).re by simp; linarith⟩)
  have hl := (Complex.continuous_re.tendsto _).comp
    ((ht.mul ((hg.tendsto.comp hz).sub hE)).const_add (res χ s : ℂ))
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

omit [Thesis.LTheory.{u}] in
theorem local_nonneg (v : FinPlace K) {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ 3 + 4 * ((χ.euler v : ℂ) * z).re + (((χ ^ 2).euler v : ℂ) * z ^ 2).re := by
  by_cases h : χ.euler v = 0
  · rw [h]
    have t := (abs_le.mp (Complex.abs_re_le_norm (((χ ^ 2).euler v : ℂ) * z ^ 2))).1
    rw [norm_mul, norm_pow, hz, one_pow, mul_one] at t
    have u : ‖((χ ^ 2).euler v : ℂ)‖ ≤ 1 := (χ ^ 2).norm_euler_le v
    rw [show ((0 : qbar) : ℂ) = 0 from rfl, zero_mul, Complex.zero_re]
    linarith
  have hu : χ.Unramified v := CFT.Hecke.euler_ne_zero.mp h
  rw [hu.euler_pow, IntermediateField.coe_pow, ← mul_pow]
  have hw : ‖(χ.euler v : ℂ) * z‖ ≤ 1 := by
    rw [norm_mul, hz, mul_one]
    exact χ.norm_euler_le v
  generalize (χ.euler v : ℂ) * z = w at *
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h2
  rw [sq, Complex.mul_re]
  linarith [sq_nonneg (1 + w.re)]

omit [Thesis.LTheory.{u}] in
theorem summand_re (p : Nat.Primes) (t : ℂ) (r : ℝ) :
    (summand (weight χ) p (t+r)).re =
      Real.log p.val * Real.exp (-(1+r)*Real.log p.val) *
      ∑ v ∈ ones K p, ((χ.euler v : ℂ) * Complex.exp ((1-t)*Real.log p.val)).re := by
  rw [summand, show -(t + r)*↑(Real.log p.val) =
    ((-(1+r)*Real.log p.val : ℝ) : ℂ) + (1-t)*Real.log p.val by push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp, ← Complex.re_sum,
    ← Complex.re_ofReal_mul, ← Finset.sum_mul]
  congr 1
  rw [Complex.ofReal_mul, weight]
  ring

theorem combo {s : ℂ} (hs : s.re = 1) {r : ℝ} (hr : 0 < r) :
    0 ≤ 3 * (F (1 : CFT.Hecke K) (1+r)).re + 4 * (F χ (s+r)).re +
      (F (χ ^ 2) ((2*s-1)+r)).re := by
  let h (χ : CFT.Hecke K) (t : ℂ) (ht : t.re = 1) := Complex.hasSum_re (F_sum χ
    (show 1 < (t+r).re by simpa [ht] using hr))
  refine HasSum.nonneg ?_ (((h 1 1 rfl).mul_left 3).add ((h _ s hs).mul_left 4) |>.add
    (h _ (2*s-1) (by simp [hs]; norm_num)))
  intro p
  rw [summand_re, summand_re, summand_re, show (1-(2*s-1)) * Real.log p.val =
    ((2 : ℕ) : ℂ) * ((1-s) * Real.log p.val) by push_cast; ring, Complex.exp_nat_mul]
  rw [mul_left_comm 3, mul_left_comm 4, ← mul_add, ← mul_add]
  have hp : 0 ≤ Real.log p.val := Real.log_nonneg (by exact_mod_cast p.property.one_lt.le)
  apply mul_nonneg (by positivity)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro v _
  rw [CFT.Hecke.euler_one, sub_self, zero_mul, Complex.exp_zero, mul_one,
    IntermediateField.coe_one, Complex.one_re, mul_one]
  generalize Real.log (p.val : ℝ) = x
  exact local_nonneg χ v (by simp [Complex.norm_exp, hs])

theorem edge {s : ℂ} (hs : s.re = 1) (hn : s ≠ 1) :
    res χ s = 0 := by
  have ht : 1 ≤ (2*s-1).re := by norm_num [hs]
  have hp : (0 : ℝ) ≤ 3 * res (1 : CFT.Hecke K) 1 + 4 * res χ s + res (χ ^ 2) (2*s-1) := by
    refine ge_of_tendsto (((limit (1 : CFT.Hecke K) le_rfl).const_mul 3).add
      ((limit χ hs.ge).const_mul 4) |>.add (limit (χ ^ 2) ht)) ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    refine (mul_nonneg hr.le (combo χ hs hr)).trans_eq ?_
    ring
  rw [res_one, ite_eq_left rfl] at hp
  norm_cast at hp
  have ht' : 2*s-1 ≠ 1 := fun he => hn (by linear_combination he / 2)
  have := res_nonpos χ hn
  have := res_nonpos (χ ^ 2) ht'
  omega

theorem nonvanishing {s : ℂ} (hs : 1 ≤ s.re) (hn : s ≠ 1) :
    L χ s ≠ 0 := by
  rcases hs.lt_or_eq with hs|hs
  · exact CFT.Hecke.L_ne_zero _ _ hs
  have hm : MeromorphicNFAt (L χ) s := CFT.Hecke.L_meromorphicNFAt _ _ _
  apply hm.meromorphicOrderAt_eq_zero_iff.mp
  simp [order_eq, edge χ hs.symm hn]

theorem boundary : BoundaryAt (weight χ) (res χ 1) := by
  obtain ⟨g, hg, he⟩ := pole χ 1
  let f (s : ℂ) := logDeriv (L χ)⁻¹ s - res χ 1 / (s-1)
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
      · next h => simp [f, hz h]
    have ha : AnalyticAt ℂ (L χ) s := CFT.Hecke.L_analyticAt _ _ (fun _ => hn)
    have h := nonvanishing χ hs hn
    have hi := ha.inv h
    have hf : ContinuousAt f s :=
      ((hi.deriv.div hi (inv_ne_zero h)).continuousAt).sub
        (continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hn))
    apply hf.congr
    filter_upwards [eventually_ne_nhds hn] with z hz
    simp [G, hz]
  refine ⟨fun s => G s - E χ s, ContinuousOn.sub
    (fun _ hs => (hc _ hs).continuousWithinAt) (E_cts χ), ?_⟩
  intro s hs
  have hn : s ≠ 1 := by rintro rfl; simp at hs
  rw [show G s - E χ s + res χ 1 / (s-1) = F χ s by
    simp only [F, G, ite_eq_right hn, f]; ring]
  exact F_sum χ hs

omit [Thesis.LTheory.{u}] in
lemma BoundaryAt.congr {w w' : Nat.Primes → ℂ} {a}
    (h : BoundaryAt w a) (e : w =ᶠ[cofinite] w') :
    BoundaryAt w' a := by
  obtain ⟨f, hc, hs⟩ := h
  have ht : {p | ¬w p = w' p}.Finite := e
  refine ⟨fun s => f s + ∑ p ∈ ht.toFinset, (summand w' p s - summand w p s),
    hc.add (continuousOn_finsetSum _ fun p _ => by unfold summand; fun_prop), ?_⟩
  intro s hs'
  rw [add_right_comm]
  refine ((hs s hs').add (hasSum_sum_of_ne_finset_zero
    (f := fun p => summand w' p s - summand w p s) (fun p hp => ?_))).congr_fun fun _ => ?_
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hp
    rw [summand, summand, hp, sub_self]
  · rw [add_sub_cancel]

omit [Thesis.LTheory.{u}] in
lemma BoundaryAt.linear {I : Type*} [Fintype I] {w : I → Nat.Primes → ℂ} {a : I → ℂ}
    (h : ∀ i, BoundaryAt (w i) (a i)) (c : I → ℂ) :
    BoundaryAt (fun p => ∑ i, c i * w i p) (∑ i, c i * a i) := by
  choose f hc hs using h
  refine ⟨_, continuousOn_finsetSum Finset.univ (fun i _ => (hc i).const_mul (c i)), ?_⟩
  intro s he
  simpa only [mul_add, mul_assoc, mul_div_assoc, summand, Finset.sum_add_distrib,
    Finset.sum_div, Finset.sum_mul] using
    hasSum_sum (s := Finset.univ) (fun i _ => (hs i s he).mul_left (c i))

/-- Analytic input for natural Chebotarev. -/
public theorem weight_boundary {I : Type*} [Fintype I] (ψ : I → CFT.Hecke K) (c : I → ℂ)
    (hc : (∑ i, if ψ i = 1 then c i else 0) = 1)
    (w : Nat.Primes → ℝ)
    (he : ∀ᶠ p in cofinite, (∑ i, c i * weight (ψ i) p) = w p) :
    Boundary w := by
  have h := BoundaryAt.linear (fun i => boundary (ψ i)) c
  have : (∑ i, c i * (res (ψ i) 1 : ℂ)) = 1 := by simpa [res_one] using hc
  rw [this] at h
  obtain ⟨f, hf, hf'⟩ := h.congr (w' := fun p => w p) he
  exact ⟨f, hf, fun s hs => by simpa only [Complex.ofReal_mul, summand] using hf' s hs⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums

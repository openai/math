module

public import OAI.NumberTheory.Transcendence.Exponential.ME.Spec
public import OAI.NumberTheory.Transcendence.Exponential.ME.Fourier
import Mathlib.Analysis.Complex.AbsMax
import OAI.NumberTheory.Transcendence.Exponential.ME.Arc
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Analytic transfer

This is the source-to-endpoint transfer in ME, for Tate as well as CM targets.

Conceptually one wants to move exponential-polynomial jets from the source
point α to the endpoint 0, compensating for the factor exp(α). Fourier
coefficients at the source can be imposed arithmetically under the binomial
hypothesis; Taylor extrapolation makes the endpoint tests tiny beside a cusp.

Here we dualize the transfer: rather than translating a function in the
time variable explicitly, approximate the test monomial at the endpoint
by a short linear combination of source tests. The error is estimated by
Taylor's series of an exponential (one variable); to get smallness of
the resulting combination we then just use high-order Schwarz in q.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME

open PowerSeries Complex Metric

variable {R : Type*} [CommSemiring R]

def sourceJet (a : R) (s n i : ℕ) : R :=
  ∑ j ∈ Finset.range (i+1), (i.choose j : R) * jet s n j * a ^ (i-j)

lemma map_sourceJet {S : Type*} [CommSemiring S] (f : R →+* S) (a : R) (s n i : ℕ) :
    f (sourceJet a s n i) = sourceJet (f a) s n i := by
  simp [sourceJet]

lemma deriv_pow_cexp (a : ℂ) (s n i : ℕ) :
    iteratedDeriv i (fun z => z ^ s * exp (a*z)) n =
      exp a ^ n * sourceJet a s n i := by
  rw [iteratedDeriv_fun_mul (by fun_prop) (by fun_prop), sourceJet, Finset.mul_sum]
  simp_rw [iteratedDeriv_pow, iteratedDeriv_cexp_const_mul, mul_comm a (n : ℂ),
    exp_nat_mul, jet, Nat.cast_mul, Nat.cast_pow]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Jet transported from source via truncated Taylor series.
`b` should be (or approximate) `exp a`. -/
def twistJet (a b : ℂ) (H r n i : ℕ) : ℂ :=
  ∑ h ∈ Finset.range H, ((-a) ^ h / h.factorial) * (b ^ n * sourceJet a (r+h) n i)

lemma twistJet_eq (a b : ℂ) (H r n i : ℕ) :
    twistJet a b H r n i =
      iteratedDeriv i (fun z =>
        (b / exp a)^n * (z^r * exp (a*z) *
          ∑ h ∈ Finset.range H, (-a*z)^h / h.factorial)) n := by
  rw [iteratedDeriv_const_mul_field]
  simp_rw [Finset.mul_sum]
  rw [iteratedDeriv_fun_sum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun h _ => ?_
    simp_rw [show ∀ z, z^r * exp (a*z) * ((-a*z)^h / h.factorial) =
      ((-a)^h / h.factorial) * (z^(r+h) * exp (a*z)) from fun z => by ring]
    rw [iteratedDeriv_const_mul_field, deriv_pow_cexp, div_pow]
    field_simp
  · intro h _
    fun_prop

private lemma pow_error {u : ℂ} {δ : ℝ} (h : ‖u - 1‖ ≤ δ) (hδ : δ ≤ 1) (n : ℕ) :
    ‖u^n - 1‖ ≤ 2^n * δ := by
  have hu : ‖u‖ ≤ 2 := by linarith [norm_sub_norm_le u 1, norm_one (α := ℂ)]
  have hd : 0 ≤ δ := (norm_nonneg _).trans h
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [show u^(n+1) - 1 = u^n - 1 + u^n * (u-1) by ring]
    grw [norm_add_le, ih, norm_mul, norm_pow, hu, h]
    rw [pow_succ]
    linarith

/-- Effect of the truncation and of using approximate b, before Cauchy. -/
private lemma trunc_error {u w : ℂ} {δ A : ℝ} (h : ‖u - 1‖ ≤ δ) (hδ : δ ≤ 1)
    (hw : ‖w‖ ≤ A) {H : ℕ} (hp : 0 < H) (hH : 2*A ≤ H) (n : ℕ) :
    ‖u^n * (exp w * (∑ j ∈ Finset.range H, (-w)^j / j.factorial)) - 1‖ ≤
      2^n * (δ + Real.exp A * (A^H * (Real.exp H / H^H) * 2)) := by
  have hA : 0 ≤ A := (norm_nonneg _).trans hw
  have hu : ‖u‖ ≤ 2 := by linarith [norm_sub_norm_le u 1, norm_one (α := ℂ)]
  have hw' : ‖-w‖ / H.succ ≤ 1/2 := by
    rw [norm_neg, div_le_iff₀ (by positivity), Nat.cast_succ]
    linarith
  have hf : ((H.factorial : ℝ))⁻¹ ≤ Real.exp H / H^H := by
    rw [le_div_iff₀' (by positivity), ← div_eq_mul_inv]
    exact Real.pow_div_factorial_le_exp _ (by positivity) _
  rw [show ∀ z, u^n * (exp w * z) - 1 =
    u^n - 1 - u^n * (exp w * (exp (-w) - z)) from fun z => by
      rw [mul_sub, ← exp_add, add_neg_cancel, exp_zero]; ring]
  grw [norm_sub_le, pow_error h hδ, norm_mul, norm_mul, norm_pow, hu,
    norm_exp_le_exp_norm, exp_bound' hw', norm_neg, hw]
  rw [mul_add, div_eq_mul_inv (‖w‖^H)]
  gcongr

def jetErr (A δ : ℝ) (H D S L : ℕ) : ℝ :=
  (L+1 : ℝ)^L * ((D+1 : ℝ)^S *
    (2^D * (δ + Real.exp A * (A^H * (Real.exp H / H^H) * 2))))

lemma norm_twistJet_sub {H D S L r n i : ℕ} (hr : r ≤ S) (hn : n ≤ D) (hi : i ≤ L)
    {a b : ℂ} {A δ : ℝ} (hA : ‖a‖ * (D+1 : ℝ) ≤ A) (hp : 0 < H) (hH : 2*A ≤ H)
    (h : ‖b / exp a - 1‖ ≤ δ) (hδ : δ ≤ 1) :
    ‖twistJet a b H r n i - jet r n i‖ ≤ jetErr A δ H D S L := by
  let g (z : ℂ) :=
    (b / exp a)^n * (z^r * exp (a*z) * ∑ j ∈ Finset.range H, (-a*z)^j / j.factorial)
  have hg : Differentiable ℂ g := by unfold g; fun_prop
  have hz : Differentiable ℂ (fun z : ℂ => z ^ r) := by fun_prop
  have eq : twistJet a b H r n i - jet r n i =
      iteratedDeriv i (fun z => g z - z^r) n := by
    rw [iteratedDeriv_fun_sub hg.contDiff.contDiffAt hz.contDiff.contDiffAt, twistJet_eq,
      iteratedDeriv_pow, jet, Nat.cast_mul, Nat.cast_pow]
  have hf : (i.factorial : ℝ) ≤ (L+1 : ℝ)^L := by
    exact_mod_cast ((Nat.factorial_le_pow i).trans
      ((Nat.pow_le_pow_left (hi.trans (Nat.le_succ L)) _).trans
        (Nat.pow_le_pow_right (by omega) hi)))
  have hA0 : 0 ≤ A := (by positivity : 0 ≤ ‖a‖ * (D+1 : ℝ)).trans hA
  have hδ0 := (norm_nonneg _).trans h
  rw [eq, jetErr]
  grw [← hf]
  conv_rhs => rw [← div_one (_ * _)]; rhs; rw [← one_pow i]
  apply norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i zero_lt_one
    (hg.fun_sub hz).diffContOnCl
  intro z hz
  have hzD : ‖z‖ ≤ (D+1 : ℝ) := by
    rw [mem_sphere, dist_eq_norm] at hz
    have := norm_sub_norm_le z (n : ℂ)
    rw [norm_natCast] at this
    linarith [show (n : ℝ) ≤ D by exact_mod_cast hn]
  have hw : ‖a*z‖ ≤ A := by grw [norm_mul, hzD]; exact hA
  unfold g
  simp_rw [neg_mul]
  rw [show ∀ Z, (b / exp a)^n * (z^r * exp (a*z) * Z) - z^r =
    z^r * ((b / exp a)^n * (exp (a*z) * Z) - 1) from fun Z => by ring,
    norm_mul, norm_pow]
  grw [trunc_error h hδ hw hp hH, hzD]
  gcongr <;> simp

lemma jet_le {r n i S D L : ℕ} (hr : r ≤ S) (hn : n ≤ D) (hi : i ≤ L) :
    jet r n i ≤ (S+1)^L * (D+1)^S := by
  unfold jet
  grw [Nat.descFactorial_le_pow, hn.trans (Nat.le_succ _)]
  have he : r ^ i ≤ (S+1)^L := (Nat.pow_le_pow_left (hr.trans (Nat.le_succ _)) i).trans
    (Nat.pow_le_pow_right (by omega) hi)
  exact Nat.mul_le_mul he (Nat.pow_le_pow_right (by omega) (by omega))

lemma frequency_le {d} (i : Fin d) : frequency i ≤ total d := Nat.sub_le ..

/-! ## Source equations -/

namespace Param

variable (p : Param)

def H := p.1^44 * p.L
def M := p.1^4 * p.k
def D := total p.d
def src := p.tests + p.H

def size : ℝ := Real.exp ((p.1 : ℝ) * p.k)
def testSize : ℝ := Real.exp ((p.1 : ℝ)^2 * p.k)

/-- Count of unknown coefficients: d² k L. -/
abbrev Var := Col p.k p.d × Fin p.L

abbrev Row := Fin p.src × Fin p.M × Fin (p.D+1)

def entry {K : Type*} [CommRing K] (a κ : K) (u : p.Row) (v : p.Var) : K :=
  κ ^ frequency v.1.1 * sourceJet a u.1 (frequency v.1.1) v.2 *
    (coeff u.2.1 (v.1.cuspSeries u.2.2.val 1) : ℤ)

lemma map_entry {K K' : Type*} [CommRing K] [CommRing K'] (f : K →+* K')
    (a κ : K) (u : p.Row) (v : p.Var) :
    f (p.entry a κ u v) = p.entry (f a) (f κ) u v := by
  simp [entry, map_sourceJet]

/-- Source conditions: the first src exponential jets, evaluated at
integer interpolation nodes in X, vanish to order M in q. -/
structure Source (a κ : ℂ) (P : p.ArrayCoeff) : Prop where
  nz : P ≠ 0
  size (v) : |(P v : ℝ)| ≤ p.size
  vanishes (u) : ∑ v, p.entry a κ u v * (P v : ℂ) = 0

/-- Cusp test with twisted jets. -/
def twist (P : p.ArrayCoeff) (a κ X θ : ℂ) (r : ℕ) (q : ℂ) : ℂ :=
  ∑ v, (P v : ℂ) * twistJet a (κ * θ) p.H r (frequency v.1.1) v.2 * v.1.cusp q X θ

variable {p} {P : p.ArrayCoeff} {a κ θ : ℂ} {r : ℕ}

lemma analyticAt_twist (P : p.ArrayCoeff) (a κ X θ r) {q : ℂ} (hq : ‖q‖ < 1) :
    AnalyticAt ℂ (p.twist P a κ X θ r) q :=
  Finset.analyticAt_fun_sum _ fun _ _ => analyticAt_const.mul (Col.analyticAt_cusp _ _ _ hq)

/-- Extend the vanishing from the source conditions to the twists:
frame interpolation and homogeneity supply the factor θ per
frequency; then sum over the Taylor extrapolation variable h. -/
lemma Source.order_twist (src : p.Source a κ P)
    (hθ : θ ≠ 0) (X) (hr : r < p.tests) :
    p.M ≤ analyticOrderAt (p.twist P a κ X θ r) 0 := by
  rw [natCast_le_analyticOrderAt_iff_coeff_taylorSeries (analyticAt_twist P a κ X θ r (by simp))]
  intro m hm
  obtain ⟨w, hw⟩ := exists_coeff_weights p.k p.d X hθ
  unfold twist
  rw [taylorSeries_fun_sum (fun _ _ => analyticAt_const.fun_mul
    (Col.analyticAt_cusp _ _ _ (by simp))), map_sum]
  simp_rw [taylorSeries_const_mul, coeff_C_mul, twistJet, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro h hh
  let u (i : Fin (total p.d + 1)) : p.Row :=
    (⟨r+h, Nat.add_lt_add hr (Finset.mem_range.mp hh)⟩, ⟨m, hm⟩, i)
  calc
    _ = ∑ v, ∑ i, ((-a)^h / h.factorial * w i) * (p.entry a κ (u i) v * (P v : ℂ)) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [mul_pow, show ∀ P A k t s c : ℂ, P * (A * (k * t * s)) * c =
        P * A * k * s * (t * c) from by intros; ring, hw, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [entry, u]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, src.vanishes, mul_zero, Finset.sum_const_zero]

/-! ## Estimates and transfer conclusion -/

variable (p)

def precision := Real.exp (-((p.1 : ℝ)^44 * p.k))

def goal := Real.exp (-((p.1 : ℝ)^43 * p.k))

def ncol : ℕ := p.d * (p.d * p.k)

def outer (V : ℝ) := (10^6 / (1 - 1/2)^7) ^ (12*p.k + p.D) * V ^ p.D

structure TransferConditions (c V A : ℝ) : Prop where
  coeff :
    p.L * (p.size * ((p.tests + 1 : ℝ)^p.L * (p.D + 1 : ℝ)^p.tests)) ≤ p.testSize
  hp : 0 < p.H
  hH : 2*A ≤ p.H
  error :
    ↑(p.ncol * p.L : ℕ) *
      (p.size * jetErr A p.precision p.H p.D p.tests p.L * p.outer V) ≤ p.goal / 2
  depth : Real.exp (-c*p.depth) ≤ 1/2
  save :
    (p.ncol * (p.testSize * p.outer V) + 1) *
      (Real.exp (-c*p.depth) / (1/2))^p.M ≤ p.goal / 2

variable {p} {c V A : ℝ}

lemma Source.coeff_bound (src : p.Source a κ P) (tc : p.TransferConditions c V A)
    (hr : r < p.tests) (j) : |(P.test r j : ℝ)| ≤ p.testSize := by
  apply le_trans _ tc.coeff
  rw [show (p.L : ℝ) = (Finset.univ : Finset (Fin p.L)).card by simp,
    ← nsmul_eq_mul, ← Finset.sum_const]
  unfold ArrayCoeff.test
  rw [Int.cast_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro i _
  rw [Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast]
  have : 0 ≤ p.size := (Real.exp_pos _).le
  refine mul_le_mul (src.size _) ?_ (by positivity) this
  exact_mod_cast jet_le hr.le (frequency_le _) i.isLt.le

lemma testCusp_eq (P : p.ArrayCoeff) (r) (q X θ : ℂ) :
    P.testCusp r q X θ =
      ∑ v, (P v : ℂ) * jet r (frequency v.1.1) v.2 * v.1.cusp q X θ := by
  rw [Fintype.sum_prod_type]
  simp [ArrayCoeff.testCusp, ArrayCoeff.test, Finset.sum_mul]

lemma Source.error (src : p.Source a κ P) (tc : p.TransferConditions c V A)
    (he : ‖κ * θ / exp a - 1‖ ≤ p.precision) (hr : r < p.tests)
    (hA : ‖a‖ * (p.D+1 : ℝ) ≤ A) (hV : 1 ≤ V)
    {q X : ℂ} (hX : ‖X‖ ≤ V) (hθ : ‖θ‖ ≤ V) (hq : ‖q‖ ≤ 1/2) :
    ‖p.twist P a κ X θ r q - P.testCusp r q X θ‖ ≤ p.goal / 2 := by
  apply le_trans _ tc.error
  rw [twist, testCusp_eq, ← Finset.sum_sub_distrib,
    show p.ncol * p.L = (Finset.univ : Finset p.Var).card from by simp [ncol, Var, Col],
    ← nsmul_eq_mul, ← Finset.sum_const]
  apply norm_sum_le_of_le
  intro v _
  rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, Complex.norm_intCast]
  have : 0 ≤ p.size := (Real.exp_pos _).le
  have hp : p.precision ≤ 1 := by
    rw [precision, Real.exp_le_one_iff, neg_nonpos]
    positivity
  have hj := norm_twistJet_sub hr.le (frequency_le v.1.1) v.2.isLt.le hA tc.hp tc.hH he hp
  exact mul_le_mul
    (mul_le_mul (src.size _) hj (norm_nonneg _) this)
    (v.1.norm_cusp_le hq (by norm_num) hV hX hθ)
    (norm_nonneg _) (mul_nonneg this ((norm_nonneg _).trans hj))

end Param

lemma schwarz_order {r B : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) {m : ℕ} (hm : m ≤ analyticOrderAt f 0)
    (hB : ∀ z, ‖z‖ = r → ‖f z‖ ≤ B) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖f z‖ ≤ B * (‖z‖ / r)^m := by
  obtain ⟨g, hg, he, -⟩ := exists_div_power hf (mem_closedBall_self hr.le) hm
  rw [he, norm_mul, norm_pow, div_pow, ← mul_div_assoc, mul_comm B, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hg.differentiableOn.diffContOnCl_ball .rfl) ?_ ?_
  · intro w hw
    have hw' : ‖w‖ = r := by simpa using frontier_ball_subset_sphere hw
    rw [le_div_iff₀' (by positivity)]
    simpa [he, hw'] using hB w hw'
  · simpa [closure_ball _ hr.ne'] using hz

namespace Param

lemma Source.deep {p : Param} {P : p.ArrayCoeff} {a κ θ : ℂ} {c V A : ℝ}
    (src : p.Source a κ P) (tc : p.TransferConditions c V A)
    (he : ‖κ * θ / exp a - 1‖ ≤ p.precision)
    (hA : ‖a‖ * (p.D+1 : ℝ) ≤ A) (hV : 1 ≤ V)
    (hθ : ‖θ‖ ≤ V) (hne : θ ≠ 0) :
    p.Deep c V θ P := by
  refine ⟨src.nz, fun r hr => src.coeff_bound tc hr, fun r hr q X hq hX => ?_⟩
  let f := p.twist P a κ X θ r
  have hf : AnalyticOnNhd ℂ f (closedBall 0 (1/2)) := by
    intro z hz
    exact analyticAt_twist _ _ _ _ _ _ (lt_of_le_of_lt (by simpa using hz) (by norm_num))
  have hb z (hz : ‖z‖ = 1/2) :
      ‖f z‖ ≤ p.ncol * (p.testSize * p.outer V) + 1 := by
    have h1 : ‖P.testCusp r z X θ‖ ≤ p.ncol * (p.testSize * p.outer V) := by
      simpa [ncol, D, outer] using
        P.norm_testCusp_le _ (src.coeff_bound tc hr) hz.le (by norm_num) hV hX hθ
    have h2 : ‖f z - P.testCusp r z X θ‖ ≤ p.goal / 2 :=
      src.error tc he hr hA hV hX hθ hz.le
    have : p.goal ≤ 1 := by rw [goal, Real.exp_le_one_iff, neg_nonpos]; positivity
    linarith [norm_sub_norm_le (f z) (P.testCusp r z X θ)]
  have hq' := hq.trans tc.depth
  have hfq : ‖f q‖ ≤ p.goal / 2 := by
    apply (schwarz_order (by norm_num) hf (src.order_twist hne X hr) hb hq').trans
    apply le_trans _ tc.save
    gcongr
    exact (norm_nonneg _).trans (hb (1/2) (by norm_num))
  have herr : ‖f q - P.testCusp r q X θ‖ ≤ p.goal / 2 :=
    src.error tc he hr hA hV hX hθ hq'
  change _ ≤ p.goal
  rw [norm_sub_rev] at herr
  linarith [norm_sub_norm_le (P.testCusp r q X θ) (f q)]

/-! ## Fixed-degree quantification from parameter estimates -/

open Filter

/-- Height budget. -/
def budget (p : Param) := (p.k : ℝ) / (p.1 : ℝ)^54

private lemma exists_k (Z m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 0 ≤ h) :
    ∃ n ≥ m, h ≤ (k (Z,n) : ℝ) ∧ (k (Z,n) : ℝ) ≤ 4*h + k (Z,m) := by
  classical
  have ex : ∃ n ≥ m, h ≤ (k (Z,n) : ℝ) := by
    obtain ⟨l, hl⟩ := exists_nat_gt h
    refine ⟨m+l, by omega, hl.le.trans (Nat.cast_le.mpr ?_)⟩
    exact (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))
  let n := Nat.find ex
  obtain ⟨hn, hn'⟩ := Nat.find_spec ex
  change m ≤ n at hn
  refine ⟨n, hn, hn', ?_⟩
  rcases hn.eq_or_lt with eq | lt
  · rw [← eq]
    linarith
  · obtain ⟨l, hl⟩ : ∃ l, n = l+1 := ⟨n-1, by omega⟩
    have hlh : (k (Z,l) : ℝ) < h := lt_of_not_ge fun bad =>
      Nat.find_min ex (show l < n by omega) ⟨by omega, bad⟩
    have hstep : k (Z,n) ≤ 4 * k (Z,l) := by
      rw [hl]
      change (l+1) * 2^(l+1) ≤ 4 * (l * 2^l)
      rw [pow_succ]
      grw [show l+1 ≤ 2*l by omega]
      exact le_of_eq (by ring)
    linarith [show (k (Z,n) : ℝ) ≤ 4 * k (Z,l) by exact_mod_cast hstep]

lemma select {Q : Param → Prop} (hq : ∀ᶠ p in large, Q p) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 ≤ h → ∃ p, Q p ∧ h ≤ p.budget ∧
      Real.exp (-C * (1+h)) * B ≤ p.precision := by
  obtain ⟨Z, hq', hz⟩ := ((eventually_curry_iff.mp hq).and (eventually_ge_atTop 1)).exists
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hq'.and (eventually_ge_atTop 1))
  have hz' : 0 < (Z : ℝ) := by exact_mod_cast hz
  refine ⟨(Z:ℝ)^44 * (4*Z^54 + k (Z,m)) + |B|, by positivity, fun h hh => ?_⟩
  obtain ⟨n, hn, hn1, hn2⟩ := exists_k Z m (hm m le_rfl).2 (h * Z^54) (by positivity)
  refine ⟨(Z,n), (hm n hn).1, (le_div_iff₀ (pow_pos hz' _)).mpr hn1, ?_⟩
  have hb : B ≤ Real.exp |B| := (le_abs_self _).trans (Real.add_one_le_exp _ |>.trans' (by linarith))
  apply le_trans (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)
  rw [← Real.exp_add, precision, Real.exp_le_exp]
  dsimp
  have hpos : 0 ≤ (Z : ℝ)^44 * k (Z,m) * h + (Z : ℝ)^98 * 4 + |B| * h := by positivity
  linear_combination (Z : ℝ)^44 * hn2 + hpos

end Param

open Filter

lemma auxiliary_of_source
    (htc : ∀ c : ℝ, 0 < c → ∀ V : ℕ → ℝ, (∀ z, 1 ≤ V z) →
      ∀ a : ℂ, ∀ᶠ p : Param in large, ∃ A, ‖a‖ * (p.D+1 : ℝ) ≤ A ∧
        p.TransferConditions c (V p.1) A)
    (hn : ∀ κ : qbar, 0 ≤ Arith.height κ)
    (hs : ∀ a : qbar, ∀ d : ℕ, ∀ᶠ p : Param in large,
      ∀ κ : qbar, (minpoly ℚ κ).natDegree ≤ d → Arith.height κ ≤ p.budget →
        ∃ P, p.Source a κ P) :
    Auxiliary := by
  intro θ hθ hob a d
  obtain ⟨c, hc, V, hob⟩ := hob
  let V' z := max 1 (max (V z) ‖θ‖)
  have hv' : ∀ z, 1 ≤ V' z := fun _ => le_max_left ..
  obtain ⟨C, hC, sel⟩ := Param.select
    (hob.and ((htc c hc V' hv' a).and (hs a d))) ‖θ / exp a‖
  refine ⟨C, hC, fun κ hd => ?_⟩
  obtain ⟨p, ⟨hob', ⟨A, hA, tc⟩, hs'⟩, hb, hprec⟩ := sel _ (hn κ)
  obtain ⟨P, src⟩ := hs' κ hd hb
  by_contra! hκ
  have he : ‖κ * θ / exp a - 1‖ ≤ p.precision := by
    rw [show (κ:ℂ) * θ / exp a - 1 = (κ - exp a / θ) * (θ / exp a) by field_simp,
      norm_mul, norm_sub_rev]
    exact (mul_le_mul_of_nonneg_right hκ.le (norm_nonneg _)).trans hprec
  have hd' := src.deep tc he hA (hv' _) (by simp [V']) hθ
  exact hob' P ⟨hd'.nz, hd'.coefficients, fun r hr q X hq hX =>
    hd'.small r hr q X hq (hX.trans (by simp [V']))⟩

end OAI.NumberTheory.Transcendence.Exponential.ME

module

public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
public import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Fast local polynomial approximation

A family of functions on a set, indexed by cost. We approximate in given
coordinates by polynomials of linear degree and linear log coefficient
mass, with exponentially small error. Here we give a formalism, and
establish local approximation of analytic functions via Taylor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport

open MvPolynomial Real Metric Filter Set
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {ι : Type*}

/-- Log coefficient mass & degree control. -/
structure PolyCost (r : ℝ) (f : MvPolynomial ι ℂ) : Prop where
  degree : f.totalDegree ≤ r
  norm_le : ‖f‖ ≤ exp r

namespace PolyCost

variable {f g : MvPolynomial ι ℂ} {r s : ℝ}


lemma nonneg (h : PolyCost r f) : 0 ≤ r := (Nat.cast_nonneg _).trans h.degree

lemma mono (h : PolyCost r f) (hrs : r ≤ s) : PolyCost s f :=
  ⟨h.degree.trans hrs, h.norm_le.trans (exp_le_exp.mpr hrs)⟩

lemma exists_cost (f : MvPolynomial ι ℂ) : ∃ r, 1 ≤ r ∧ PolyCost r f :=
  ⟨f.totalDegree+‖f‖+1, by linarith [norm_nonneg f, Nat.cast_nonneg (α := ℝ) f.totalDegree],
    by linarith [norm_nonneg f],
    le_trans (by linarith [Nat.cast_nonneg (α := ℝ) f.totalDegree]) (add_one_le_exp _)⟩

lemma zero : PolyCost 0 (0 : MvPolynomial ι ℂ) := ⟨by simp, by simp⟩
lemma one : PolyCost 0 (1 : MvPolynomial ι ℂ) := ⟨by simp, by simp⟩

lemma const {a : ℂ} (hr : 0 ≤ r) (ha : ‖a‖ ≤ exp r) :
    PolyCost r (C (σ := ι) a) :=
  ⟨by simpa, by simpa [norm_C]⟩

lemma neg (h : PolyCost r f) : PolyCost r (-f) :=
  ⟨by simpa using h.degree, by simpa using h.norm_le⟩

lemma mul (h : PolyCost r f) (h' : PolyCost s g) : PolyCost (r+s) (f*g) where
  degree := (Nat.cast_le.mpr (totalDegree_mul ..)).trans
    (by rw [Nat.cast_add]; exact add_le_add h.degree h'.degree)
  norm_le := by
    rw [exp_add]
    exact (norm_mul_le ..).trans
      (mul_le_mul h.norm_le h'.norm_le (by positivity) (exp_nonneg _))


lemma pow (h : PolyCost r f) (n : ℕ) : PolyCost (n*r) (f^n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact ih.mul h

lemma prod {κ : Type*} (t : Finset κ) (p : κ → MvPolynomial ι ℂ)
    (h : ∀ i, PolyCost r (p i)) :
    PolyCost (t.card * r) (∏ i ∈ t, p i) := by
  classical
  induction t using Finset.induction with
  | empty => simpa using one
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact (h i).mul ih

lemma add (h : PolyCost r f) (h' : PolyCost r g) : PolyCost (r+1) (f+g) where
  degree := (Nat.cast_le.mpr (totalDegree_add ..)).trans
    (by rw [Nat.cast_max]; exact (max_le h.degree h'.degree).trans (by linarith))
  norm_le := by
    rw [exp_add]
    exact (norm_add_le ..).trans ((add_le_add h.norm_le h'.norm_le).trans
      (by nlinarith [add_one_le_exp 1, exp_pos r]))

lemma sub (h : PolyCost r f) (h' : PolyCost r g) : PolyCost (r+1) (f-g) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg


lemma sum {κ : Type*} {t : Finset κ} {p : κ → MvPolynomial ι ℂ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : t.card ≤ exp s)
    (h : ∀ i ∈ t, PolyCost r (p i)) : PolyCost (r+s) (∑ i ∈ t, p i) where
  degree := by
    apply le_trans _ (show r ≤ r+s by linarith)
    rw [← Nat.le_floor_iff hr]
    exact totalDegree_finsetSum_le fun i hi => Nat.le_floor (h i hi).degree
  norm_le := by
    apply le_trans (norm_sum_le_of_le _ fun i hi => (h i hi).norm_le)
    rw [Finset.sum_const, nsmul_eq_mul, add_comm, exp_add]
    gcongr

lemma eval_le (h : PolyCost r f) (hs : 0 ≤ s) {x : ι → ℂ} (hx : ∀ i, ‖x i‖ ≤ exp s) :
    ‖eval x f‖ ≤ exp ((1+s)*r) := by
  apply le_trans (norm_eval_le_pow (one_le_exp hs) hx f)
  rw [mul_comm _ r, mul_add, mul_one, exp_add, ← exp_nat_mul]
  exact mul_le_mul h.norm_le (exp_le_exp.mpr (by gcongr; exact h.degree))
    (exp_nonneg _) (exp_nonneg _)

end PolyCost


variable {D : Type*}

/-- On subset `s`, the family `F` (indexed by cost ≥1) admits fast polynomial
approximation in the coordinates `z`. -/
def FastApprox (z : D → ι → ℂ) (F : ℝ → Set (D → ℂ)) (s : Set D) : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ r : ℝ, 1 ≤ r → ∀ f ∈ F r, ∀ u : ℝ, r ≤ u →
    ∃ p, PolyCost (B*u) p ∧ ∀ x ∈ s, ‖eval (z x) p - f x‖ ≤ exp (-u)

namespace FastApprox

variable {z : D → ι → ℂ} {F : ℝ → Set (D → ℂ)} {s t : Set D}

lemma empty : FastApprox z F ∅ :=
  ⟨1, le_rfl, fun _ hr _ _ _ hu => ⟨0, PolyCost.zero.mono (by linarith), by simp⟩⟩

lemma mono (h : FastApprox z F s) (ht : t ⊆ s) : FastApprox z F t := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨B,hB, fun r hr f hf u hu => ?_⟩
  obtain ⟨p,hp,he⟩ := h r hr f hf u hu
  exact ⟨p,hp, fun x hx => he x (ht hx)⟩

end FastApprox

/-! ### Multivariate Taylor estimates -/

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]


section
variable {x : E} {R C : ℝ} {f : E → F}

lemma norm_fderiv_le (hR : 0 < R)
    (h : DifferentiableOn ℂ f (ball x R)) (hb : ∀ y ∈ ball x R, ‖f y‖ ≤ C) :
    ‖fderiv ℂ f x‖ ≤ 2*C/R := by
  apply Complex.norm_fderiv_le_div_of_mapsTo_ball h _ hR
  intro y hy
  rw [mem_closedBall, two_mul]
  exact (dist_le_norm_add_norm ..).trans (add_le_add (hb y hy) (hb x (mem_ball_self hR)))


/-- Taylor series with normalized symmetric coefficients. -/
def series (f : E → F) (x : E) : FormalMultilinearSeries ℂ E F :=
  fun n => (n.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ n f x

variable [CompleteSpace F]

lemma iterated_bound
    (hf : AnalyticOnNhd ℂ f (ball x R)) (hb : ∀ y ∈ ball x R, ‖f y‖ ≤ C)
    (n : ℕ) {r : ℝ} (hr : 0 < r) (y : E) (hy : dist y x + n*r < R) :
    ‖iteratedFDeriv ℂ n f y‖ ≤ C * (2/r)^n := by
  induction n generalizing y with
  | zero => simpa [norm_iteratedFDeriv_zero] using hb y (by simpa using hy)
  | succ n ih =>
    have hs (z) (hz : z ∈ ball y r) : dist z x + n*r < R := by
      rw [mem_ball] at hz
      push_cast at hy
      linarith [dist_triangle z y x]
    have hm : ball y r ⊆ ball x R := fun z hz => mem_ball.mpr
      (by linarith [hs z hz, show (0 : ℝ) ≤ n*r by positivity])
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.norm_map]
    exact (norm_fderiv_le hr ((hf.iteratedFDeriv n).differentiableOn.mono hm)
      (fun z hz => ih z (hs z hz))).trans (by rw [pow_succ]; apply le_of_eq; ring)


lemma norm_series_le (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (ball x R)) (hb : ∀ y ∈ ball x R, ‖f y‖ ≤ C) (n : ℕ) :
    ‖series f x n‖ ≤ C * (4 * exp 1 / R)^n := by
  rw [series, norm_smul, norm_inv, Complex.norm_natCast]
  rcases n.eq_zero_or_pos with he|hn
  · subst n; simpa [norm_iteratedFDeriv_zero] using hb x (mem_ball_self hR)
  have hc := (norm_nonneg _).trans (hb x (mem_ball_self hR))
  have hn' : 0 < (n : ℝ) := by positivity
  have hy : dist x x + n * (R/(2*n)) < R := by
    rw [dist_self, zero_add, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  calc
    _ ≤ (n.factorial : ℝ)⁻¹ * (C * (2/(R/(2*n)))^n) := by
      gcongr; exact iterated_bound hf hb n (by positivity) _ hy
    _ = C * ((4/R)^n * ((n : ℝ)^n / n.factorial)) := by
      rw [show 2/(R/(2*n)) = 4/R * n by field_simp; ring, mul_pow]; ring
    _ ≤ C * ((4/R)^n * exp n) := by
      gcongr; exact pow_div_factorial_le_exp _ hn'.le _
    _ = _ := by
      rw [← mul_one (n : ℝ), exp_nat_mul, ← mul_pow]
      ring


lemma hasSum_series (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (ball x R)) (hb : ∀ y ∈ ball x R, ‖f y‖ ≤ C)
    {y : E} (hy : ‖y‖ < R/(4 * exp 1)) :
    HasSum (fun n => series f x n fun _ => y) (f (x+y)) := by
  let := NormedSpace.restrictScalars ℝ ℂ E
  let r : NNReal := ⟨R/(4*exp 1), by positivity⟩
  have er : (r : ℝ) = R/(4*exp 1) := rfl
  have rp : 0 < (r : ℝ) := by rw [er]; positivity
  have hr : (r : ℝ) ≤ R :=
    div_le_self hR.le (by linarith [add_one_le_exp 1])
  have hs : (r : ENNReal) ≤ (series f x).radius := by
    apply FormalMultilinearSeries.le_radius_of_bound _ C
    intro n
    apply le_trans (mul_le_mul_of_nonneg_right (norm_series_le hR hf hb n) (by positivity))
    rw [mul_assoc, ← mul_pow,
      show 4*exp 1/R * (r : ℝ) = 1 by rw [er]; field_simp, one_pow, mul_one]
  have hs' : ball (0 : E) r ⊆ eball 0 (series f x).radius := by
    rw [← eball_coe]; exact eball_subset_eball hs
  have he : EqOn (series f x).sum (fun z => f (x+z)) (ball 0 r) := by
    refine (FormalMultilinearSeries.analyticOnNhd.mono hs').eqOn_of_preconnected_of_eventuallyEq
      ?_ (convex_ball ..).isPreconnected (mem_ball_self rp) ?_

    · intro z hz
      have hm : x+z ∈ ball x R := ball_subset_ball hr (by simpa using hz)
      exact (hf _ hm).comp (analyticAt_const.add analyticAt_id)
    · obtain ⟨p,a,ha⟩ := hf _ (mem_ball_self hR)
      filter_upwards [eball_mem_nhds (0 : E) ha.r_pos] with z hz
      simpa [FormalMultilinearSeries.sum, series] using (ha.hasSum_iteratedFDeriv hz).tsum_eq
  have hm : y ∈ ball (0 : E) r := by simpa [er] using hy
  have eq : (series f x).sum y = f (x+y) := he hm
  rw [← eq]
  exact (series f x).hasSum (hs' hm)


lemma remainder_le (hR : 0 < R) {b : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball x R)) (hb : ∀ y ∈ ball x R, ‖f y‖ ≤ exp b)
    {y : E} (hy : ‖y‖ < exp (-1) * (R/(4*exp 1))) (N : ℕ) :
    ‖(∑ n ∈ Finset.range N, series f x n fun _ => y) - f (x+y)‖ ≤
      exp (b+1-N) := by
  have he : exp (-1) ≤ 1/2 := by
    rw [exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp 1])
  have hlt : exp (-1) < 1 := by linarith
  have hs := hasSum_series hR hf hb
    (hy.trans_le (mul_le_of_le_one_left (by positivity) hlt.le))
  have hn (n) : ‖series f x n (fun _ => y)‖ ≤ exp b * exp (-1)^n := by
    apply le_trans (ContinuousMultilinearMap.le_opNorm ..)
    rw [Finset.prod_const, Finset.card_fin]
    apply le_trans (mul_le_mul (norm_series_le hR hf hb n)
      (pow_le_pow_left₀ (by positivity) hy.le n) (by positivity) (by positivity))
    rw [mul_assoc, ← mul_pow,
      show 4*exp 1/R * (exp (-1) * (R/(4*exp 1))) = exp (-1) by field_simp]

  apply le_trans (norm_sub_le_of_geometric_bound_of_hasSum hlt hn hs N)
  rw [div_eq_mul_inv, show b+1-N = b + N*(-1) + 1 by ring, exp_add, exp_add, exp_nat_mul]
  gcongr
  have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 1/2) (by linarith : 1/2 ≤ 1-exp (-1))
  norm_num at hi
  linarith [add_one_le_exp 1]

end

/-! ### Multilinear to polynomial -/

variable [Fintype ι]


lemma multilinear_approx (x : ι → ℂ) {n : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (L : (ι → ℂ) [×n]→L[ℂ] ℂ) (hL : ‖L‖ ≤ exp b) :
    ∃ p, PolyCost (b + n * (‖x‖+2+Fintype.card ι)) p ∧
      ∀ y, eval y p = L (fun _ => y-x) := by
  classical
  let e (i : ι) : ι → ℂ := Pi.single i 1
  let z (i : ι) := X i - C (x i)
  have hz (i) : PolyCost (‖x‖+2) (z i) := by
    rw [show ‖x‖+2 = (‖x‖+1)+1 by ring]
    apply PolyCost.sub
    · refine ⟨?_, ?_⟩
      · simp
      · rw [norm_X]; exact one_le_exp (by positivity)
    · exact PolyCost.const (by positivity)
        ((norm_le_pi_norm x i).trans (le_trans (by linarith) (add_one_le_exp _)))
  refine ⟨∑ w : Fin n → ι, C (L (fun i => e (w i))) * ∏ i, z (w i), ?_, ?_⟩
  · rw [mul_add, ← add_assoc]
    apply PolyCost.sum (by positivity) (by positivity)
    · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity)
        (le_trans (by linarith) (add_one_le_exp _)) _
    intro w _
    apply PolyCost.mul
    · apply PolyCost.const hb
      exact (L.le_opNorm _).trans (by simpa [e, Pi.norm_single] using hL)

    · simpa using PolyCost.prod Finset.univ (fun i => z (w i)) (fun _ => hz _)
  · intro y
    have h : y-x = ∑ i, ((y-x) i) • e i := by
      funext j; simp [e, Pi.single_apply]
    rw [h, map_sum, L.map_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [L.map_smul_univ]
    simp [z, mul_comm]


/-- Exponential approximation on a smaller ball by Taylor. -/
lemma approx_analytic (x : ι → ℂ) {R A : ℝ} (hR : 0 < R) (hA : 0 ≤ A) :
    ∃ δ > 0, ∃ B : ℝ, 1 ≤ B ∧
      ∀ (g : (ι → ℂ) → ℂ) (u : ℝ), 1 ≤ u → AnalyticOnNhd ℂ g (ball x R) →
        (∀ y ∈ ball x R, ‖g y‖ ≤ exp (A*u)) →
          ∃ p, PolyCost (B*u) p ∧ ∀ y ∈ ball x δ, ‖eval y p - g y‖ ≤ exp (-u) := by
  let t := 4 * exp 1 / R
  let c := ‖x‖ + 2 + Fintype.card ι
  let B := A + (A+3)*(t+c+1)
  have ht : 0 ≤ t := by unfold t; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hB : 1 ≤ B := by
    apply le_add_of_nonneg_of_le hA
    exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  refine ⟨exp (-1) * (R/(4*exp 1)), by positivity, B,hB, fun g u hu hg hb => ?_⟩
  have hu0 : 0 ≤ u := by linarith
  have hL (n) : ‖series g x n‖ ≤ exp (A*u + n*t) := by
    apply le_trans (norm_series_le hR hg hb n)
    rw [exp_add, exp_nat_mul]
    gcongr
    exact le_trans (show t ≤ t+1 by linarith) (add_one_le_exp _)

  choose p hp hv using fun n => multilinear_approx x (by positivity) _ (hL n)
  let N := ⌈(A+2)*u⌉₊
  have nlo : (A+2)*u ≤ N := Nat.le_ceil _
  have nhi : N ≤ (A+3)*u :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ (A+2)*u)).le.trans (by linarith)
  refine ⟨∑ n ∈ Finset.range N, p n, ?_, fun y hy => ?_⟩
  · rw [show B*u = (A*u + (A+3)*u*t + (A+3)*u*c) + (A+3)*u by unfold B; ring]
    apply PolyCost.sum (by positivity) (by positivity)
    · rw [Finset.card_range]; linarith [add_one_le_exp ((A+3)*u)]
    intro n hn
    have hn' : n ≤ (A+3)*u := (Nat.cast_le.mpr (Finset.mem_range.mp hn).le).trans nhi
    apply (hp n).mono
    change A*u + n*t + n*c ≤ _
    gcongr
  · simp_rw [map_sum, hv]
    have h := remainder_le hR hg hb (mem_ball_iff_norm.mp hy) N
    rw [add_sub_cancel] at h
    exact h.trans (exp_le_exp.mpr (by linarith))


open scoped Topology

variable [CompleteSpace E] {x : E} {z : E → ι → ℂ}

lemma analytic_left_inverse (hz : AnalyticAt ℂ z x)
    (hi : Function.Injective (fderiv ℂ z x)) :
    ∃ w : (ι → ℂ) → E, AnalyticAt ℂ w (z x) ∧ ∀ᶠ y in 𝓝 x, w (z y) = y := by
  obtain ⟨g,hg⟩ := (fderiv ℂ z x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let l := g.toContinuousLinearMap
  let i := ContinuousLinearEquiv.refl ℂ E
  have he : l.comp (fderiv ℂ z x) = i.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun v => LinearMap.congr_fun hg v
  have h : HasStrictFDerivAt (l ∘ z) i.toContinuousLinearMap x :=
    he ▸ l.hasStrictFDerivAt.comp x hz.hasStrictFDerivAt
  let r := h.toOpenPartialHomeomorph _
  have hr : AnalyticAt ℂ (r.symm : E → E) (l (z x)) :=
    r.analyticAt_symm' h.mem_toOpenPartialHomeomorph_source
      ((l.analyticAt _).comp hz) h.hasFDerivAt.fderiv
  exact ⟨_, hr.comp (l.analyticAt _), h.eventually_left_inverse⟩


/-- Locally analytic with linear log-cost bound. -/
def AnalyticBoundedAt (G : ℝ → Set (E → ℂ)) (x : E) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ y in 𝓝 x, ∀ r : ℝ, 1 ≤ r →
    ∀ f ∈ G r, AnalyticAt ℂ f y ∧ ‖f y‖ ≤ exp (A*r)

/-- Local fast approximation. -/
theorem AnalyticBoundedAt.fast {G : ℝ → Set (E → ℂ)} (h : AnalyticBoundedAt G x)
    (hz : AnalyticAt ℂ z x) (hi : Function.Injective (fderiv ℂ z x)) :
    ∃ s ∈ 𝓝 x, FastApprox z G s := by
  obtain ⟨A,hA,h⟩ := h
  obtain ⟨w,hw,he⟩ := analytic_left_inverse hz hi
  have ht : Tendsto w (𝓝 (z x)) (𝓝 x) := by
    simpa [ContinuousAt, he.self_of_nhds] using hw.continuousAt
  obtain ⟨R,hR,hb⟩ := Metric.mem_nhds_iff.mp
    (hw.eventually_analyticAt.and (ht.eventually h))
  obtain ⟨δ,hδ,B,hB,ha⟩ := approx_analytic (z x) hR hA
  refine ⟨{y | w (z y) = y} ∩ z ⁻¹' ball (z x) δ,
    inter_mem he (hz.continuousAt (ball_mem_nhds _ hδ)),
    B,hB, fun r hr f hf u hu => ?_⟩

  obtain ⟨p,hp,hv⟩ := ha (f ∘ w) u (hr.trans hu)
    (fun _ hy => ((hb hy).2 r hr f hf).1.comp (hb hy).1)
    (fun _ hy => ((hb hy).2 r hr f hf).2.trans (exp_le_exp.mpr (by gcongr)))
  refine ⟨p,hp, fun y hy => ?_⟩
  simpa [show w (z y) = y from hy.1] using hv (z y) hy.2

end OAI.NumberTheory.Transcendence.Exponential.Transport

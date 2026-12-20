module
public import OAI.NumberTheory.ShaAV.Metric.Transport
public import OAI.NumberTheory.ShaAV.Metric.Rat
public import OAI.NumberTheory.RankCircuits.EC.Quadratic
import OAI.NumberTheory.ShaFiniteness.Green.Height

/-!
# Quadratic height

Adapted from `ShaFiniteness.Green.Height`. In particular, to get
nonnegativity we use quadraticity (from the local para isometries
and the product formula) and any global lower bound (which we have
by adelic comparison to naive metrics).
-/

public section
noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Real Filter

namespace SAV

lemma PV.cofinite_size (X : PV) {x : X} (hx : X.Rat alg x) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp p, X.size (.fin e) x = 1 := by
  filter_upwards [eventually_all.mpr fun i => cofinite_v_le_one (hx i)] with p hp e
  exact le_antisymm ((World.fin e).sup_le zero_le_one fun i => hp i e) (X.one_le_size ..)

lemma PV.wFinite_log_size (X : PV) {x : X} (hx : X.Rat alg x) :
    WFinite (fun w => log (X.size w x)) := by
  obtain ⟨K, _, h⟩ := hx.exists_numberField
  refine ⟨⟨K, inferInstance, fun _ _ he => congrArg _ (h.over_size he)⟩, ?_⟩
  filter_upwards [X.cofinite_size hx] with p hp e
  rw [hp, log_one]

namespace AV

variable [MetricKit] (X : AV) [X.Standard] [X.Algebraic] {x y : X}

lemma cofinite_weight (hx : X.Rat alg x) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp p, X.weight (.fin e) x = 1 := by
  filter_upwards [X.slack.cofinite, X.cofinite_size hx] with p hs h e
  rw [X.weight_eq (hs e), h, inv_one]

lemma wFinite_log_weight (hx : X.Rat alg x) :
    WFinite (fun w => log (X.weight w x)) := by
  obtain ⟨K, _, hK⟩ := Algebraic.exists_defined (X := X)
  obtain ⟨L, _, hL⟩ := hx.exists_numberField
  refine ⟨⟨K ⊔ L, inferInstance,
    (hK.mono le_sup_left).over_log_weight (hL.mono le_sup_right)⟩, ?_⟩
  filter_upwards [X.cofinite_weight hx] with p hp e
  rw [hp, log_one]

lemma log_weight_para (w : World) (x y : X) :
    log (w.v (X.para x y)) + 2 * (log (X.weight w x) + log (X.weight w y)) =
      log (X.weight w (x+y)) + log (X.weight w (x-y)) := by
  have hv : 0 < w.v (X.para x y) := w.v.pos (X.para_ne_zero x y)
  symm
  rw [← log_mul, ← X.weight_para, log_mul, log_mul, log_pow, log_pow]
  · push_cast; ring
  all_goals mist only [hv]

lemma height_parallelogram (hx : X.Rat alg x) (hy : X.Rat alg y) :
    X.height (x+y) + X.height (x-y) = 2 * (X.height x + X.height y) := by
  unfold height
  have h := asum_congr fun w => X.log_weight_para w x y
  rw [asum_add, asum_add, asum_const_mul, asum_add,
    asum_log_v (X.defined_alg.para_mem hx hy)] at h
  linarith

lemma quadratic_height : Quadratic (fun x : X.defined_alg.ratGroup => X.height x) :=
  fun x y => X.height_parallelogram x.property y.property

lemma height_nonneg (hx : X.Rat alg x) : 0 ≤ X.height x := by
  have hq : Quadratic (fun x : X.defined_alg.ratGroup => -X.height x) :=
    fun x y => by linarith [X.quadratic_height x y]
  apply neg_nonpos.mp
  exact nonpos_of_quadratic hq (fun x => by
    rw [height, neg_neg]
    exact asum_mono (X.wFinite_log_weight x.property) X.slack.wFinite_log fun _ =>
      log_le_log (X.weight_pos ..) (X.weight_le ..)) ⟨x,hx⟩

@[simp] lemma height_zero : X.height 0 = 0 := X.quadratic_height.zero

lemma height_neg (hx : X.Rat alg x) : X.height (-x) = X.height x :=
  X.quadratic_height.neg ⟨x,hx⟩

lemma height_nsmul (n : ℕ) (hx : X.Rat alg x) :
    X.height (n • x) = n ^ 2 * X.height x :=
  X.quadratic_height.nsmul n ⟨x,hx⟩

lemma height_zsmul (n : ℤ) (hx : X.Rat alg x) :
    X.height (n • x) = n ^ 2 * X.height x :=
  X.quadratic_height.zsmul n ⟨x,hx⟩

variable {X} in
lemma Stable.height_act {g : AutC} (hg : X.Stable g) (hx : X.Rat alg x) :
    X.height (X.act g x) = X.height x := by
  unfold height
  simp_rw [hg.weight_act]
  rw [asum_wact (X.wFinite_log_weight hx) g]

lemma height_eq_of_nsmul {n : ℕ} (hn : 0 < n)
    (hx : X.Rat alg x) (hy : X.Rat alg y) (h : n • x = n • y) :
    X.height x = X.height y := by
  apply mul_left_cancel₀ (show (n:ℝ)^2 ≠ 0 by positivity)
  rw [← X.height_nsmul n hx, ← X.height_nsmul n hy, h]

lemma height_of_nsmul_eq_zero {n : ℕ} (hn : 0 < n)
    (hx : X.Rat alg x) (h : n • x = 0) : X.height x = 0 := by
  rw [X.height_eq_of_nsmul hn hx X.defined_alg.rat_zero (by simp [h]), X.height_zero]

lemma height_tors (hx : X.Rat alg x) (h : IsOfFinAddOrder x) : X.height x = 0 := by
  obtain ⟨n, hn, he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
  exact X.height_of_nsmul_eq_zero hn hx he

lemma height_add_tors (hx : X.Rat alg x) (hy : X.Rat alg y) (h : IsOfFinAddOrder y) :
    X.height (x+y) = X.height x := by
  obtain ⟨n, hn, he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
  exact X.height_eq_of_nsmul hn (X.defined_alg.rat_add hx hy) hx (by rw [smul_add, he, add_zero])

lemma height_add_le (hx : X.Rat alg x) (hy : X.Rat alg y) :
    X.height (x+y) ≤ 2 * (X.height x + X.height y) := by
  linarith [X.height_parallelogram hx hy, X.height_nonneg (X.defined_alg.rat_sub hx hy)]

lemma height_sub_le (hx : X.Rat alg x) (hy : X.Rat alg y) :
    X.height (x-y) ≤ 2 * (X.height x + X.height y) := by
  linarith [X.height_parallelogram hx hy, X.height_nonneg (X.defined_alg.rat_add hx hy)]

lemma sqrt_height_add (hx : X.Rat alg x) (hy : X.Rat alg y) :
    √(X.height (x+y)) ≤ √(X.height x) + √(X.height y) := by
  have h : X.height (x+y) - X.height x - X.height y ≤
      2 * √(X.height x) * √(X.height y) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, sq_sqrt (X.height_nonneg hx), sq_sqrt (X.height_nonneg hy),
      show (2:ℝ)^2 = 4 by norm_num]
    exact quadratic_cauchy X.quadratic_height
      (fun x => X.height_nonneg x.property) ⟨x,hx⟩ ⟨y,hy⟩
  rw [sqrt_le_iff]
  constructor
  · positivity
  · rw [add_sq, sq_sqrt (X.height_nonneg hx), sq_sqrt (X.height_nonneg hy)]
    linarith

lemma sqrt_height_sub (hx : X.Rat alg x) (hy : X.Rat alg y) :
    √(X.height (x-y)) ≤ √(X.height x) + √(X.height y) := by
  simpa [sub_eq_add_neg, X.height_neg hy] using X.sqrt_height_add hx (X.defined_alg.rat_neg hy)

lemma sqrt_height_sum {ι : Type*} {f : ι → X} {s : Finset ι}
    (h : ∀ i ∈ s, X.Rat alg (f i)) :
    √(X.height (∑ i ∈ s, f i)) ≤ ∑ i ∈ s, √(X.height (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    obtain ⟨h1,h2⟩ := h
    exact (X.sqrt_height_add h1 (X.defined_alg.ratGroup.sum_mem h2)).trans
      (by gcongr; exact ih h2)

lemma height_sum_le {ι : Type*} {f : ι → X} {s : Finset ι}
    (h : ∀ i ∈ s, X.Rat alg (f i)) :
    X.height (∑ i ∈ s, f i) ≤ s.card * ∑ i ∈ s, X.height (f i) := by
  rw [← sq_sqrt (X.height_nonneg (X.defined_alg.ratGroup.sum_mem h))]
  refine (pow_le_pow_left₀ (sqrt_nonneg _) (X.sqrt_height_sum h) 2).trans ?_
  have eq : ∑ i ∈ s, √(X.height (f i))^2 = ∑ i ∈ s, X.height (f i) :=
    Finset.sum_congr rfl (fun i hi => sq_sqrt (X.height_nonneg (h i hi)))
  simpa [eq] using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ))
    (fun i => √(X.height (f i)))

lemma abs_height_sub (hx : X.Rat alg x) :
    |X.height x - asum (fun w => log (X.size w x))| ≤
      asum (fun w => log (X.slack w)) := by
  rw [height, show ∀ a b : ℝ, -a - b = -(a+b) by intros; ring, abs_neg]
  -- (-a)-b = -(a+b)
  rw [← asum_add, abs_le]
  constructor
  · rw [← asum_neg]
    apply asum_mono X.slack.wFinite_log.neg
      ((X.wFinite_log_weight hx).add (X.wFinite_log_size hx))
    intro w
    rw [← log_inv, ← log_mul (by mist only) (by mist only)]
    exact log_le_log (inv_pos.mpr (X.slack.pos w)) (X.weight_lower w x)
  · apply asum_mono ((X.wFinite_log_weight hx).add (X.wFinite_log_size hx))
      X.slack.wFinite_log
    intro w
    rw [← log_mul (by mist only) (by mist only)]
    exact log_le_log (mul_pos (X.weight_pos ..) (X.size_pos ..)) (X.weight_upper ..)

end AV
end SAV

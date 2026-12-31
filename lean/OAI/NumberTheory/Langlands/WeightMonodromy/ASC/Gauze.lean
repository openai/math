module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Economy
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Invariance
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.GaussianPair

/-!
# Gauze for Gaussian flags and recipe budgets

An L² estimate for clipping a centered Gaussian, via
an exponential moment parameter shifted to also work
for small thresholds.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC

open _root_.MeasureTheory ProbabilityTheory Real
open scoped NNReal

private noncomputable def pinch (r x : ℝ) : ℝ := max (-r) (min x r)

private theorem pinch_neg {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    pinch r (-x) = -pinch r x := by
  unfold pinch
  rcases le_total r x with h|h
  · rw [min_eq_right h, max_eq_right (by linarith : -r ≤ r),
      min_eq_left (by linarith), max_eq_left (by linarith)]
  rw [min_eq_left h, max_eq_right (le_min (neg_le_neg h) (by linarith))]
  rcases le_total (-r) x with k|k
  · rw [max_eq_right k, min_eq_left (by linarith)]
  · rw [max_eq_left k, min_eq_right (by linarith), neg_neg]

private theorem point_exp {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (x : ℝ) :
    t^2 * (x - pinch r x)^2 ≤
      (2 * exp (-t * r)) * (exp (t*x) + exp (-t*x)) := by
  have hs {y : ℝ} (hy : r ≤ y) :
      t^2 * (y - r)^2 ≤ (2 * exp (-t*r)) * exp (t*y) := by
    rw [← mul_pow, mul_assoc, ← exp_add, show -t*r + t*y = t*(y-r) by ring]
    have := Real.pow_div_factorial_le_exp _ (mul_nonneg ht (sub_nonneg.mpr hy)) 2
    norm_num [Nat.factorial] at this
    linarith

  unfold pinch
  rcases le_total r x with h|h
  · rw [min_eq_right h, max_eq_right (by linarith : -r ≤ r), mul_add]
    exact (hs h).trans (le_add_of_nonneg_right (by positivity))
  rw [min_eq_left h]
  rcases le_total x (-r) with k|k
  · rw [max_eq_left k, show x - -r = -(-x - r) by ring, neg_sq, mul_add, neg_mul t x, ← mul_neg]
    exact (hs (by linarith : r ≤ -x)).trans (le_add_of_nonneg_left (by positivity))
  · rw [max_eq_right k, sub_self, zero_pow (by decide), mul_zero]
    positivity

private theorem mgf_pinch (v : ℝ≥0) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    t^2 * (∫ x, (x - pinch r x)^2 ∂gaussianReal 0 v)
      ≤ 4 * exp (-t*r + v*t^2/2) := by
  rw [← integral_const_mul]
  have hi (s : ℝ) : Integrable (fun x => exp (s*x)) (gaussianReal 0 v) :=
    integrable_exp_mul_gaussianReal s
  apply le_trans (integral_mono_of_nonneg
    (ae_of_all _ (fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    (((hi t).add (hi (-t))).const_mul _)
    (ae_of_all _ (point_exp ht hr)))
  change (∫ x, _ * (exp (t*x) + exp (-t*x)) ∂gaussianReal 0 v) ≤ _
  rw [integral_const_mul, integral_add (hi t) (hi (-t))]
  change _ * (mgf id _ t + mgf id _ (-t)) ≤ _
  simp only [mgf_id_gaussianReal, zero_mul, zero_add, neg_sq]
  rw [exp_add]
  exact le_of_eq (by ring)

private theorem sqrt_pinch {v : ℝ≥0} {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hv : (v : ℝ) ≤ a^2/16) :
    √(∫ x, (x - pinch r x)^2 ∂gaussianReal 0 v) ≤ a * exp (-((r/a)^2)) := by
  let t := 4 * (1 + r/a) / a
  have ht : 0 < t := by unfold t; positivity
  have hu : 0 ≤ r/a := by positivity
  have h₁ : 16 ≤ t^2 * a^2 := by
    rw [← mul_pow]
    unfold t
    rw [div_mul_cancel₀ _ ha.ne']
    nlinarith
  have h₂ : -t*r + v*t^2/2 ≤ 1 + (-((r/a)^2) + -((r/a)^2)) := by
    calc
      _ ≤ -t*r + (a^2/16)*t^2/2 := by gcongr
      _ = -4*(r/a)*(1+r/a) + (1+r/a)^2/2 := by
        unfold t
        field_simp
        ring
      _ ≤ _ := by nlinarith

  apply (sqrt_le_iff).2
  refine ⟨by positivity, ?_⟩
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos ht)).mp
  apply (mgf_pinch v ht.le hr).trans
  apply (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₂) (by norm_num : (0:ℝ) ≤ 4)).trans
  rw [exp_add, exp_add, ← mul_assoc, mul_pow a, ← mul_assoc (t^2), pow_two (exp _)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_trans _ h₁
  have hh : exp (1/2) ≤ 2 := by
    have := add_one_le_exp (-(1/2))
    rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)] at this
    norm_num at this
    exact this
  have he : exp 1 ≤ 2*2 := by
    rw [show (1:ℝ) = 1/2 + 1/2 by norm_num, exp_add]
    gcongr
  linarith

private theorem integral_pinch (v : ℝ≥0) {r : ℝ} (hr : 0 ≤ r) :
    (∫ x, pinch r x ∂gaussianReal 0 v) = 0 := by
  have hg : (gaussianReal 0 v).map (fun x => -x) = gaussianReal 0 v := by
    rw [gaussianReal_map_neg, neg_zero]
  have h := congrArg (fun μ => ∫ x, pinch r x ∂μ) hg
  rw [integral_map (by fun_prop) (by unfold pinch; fun_prop)] at h
  simp only [pinch_neg hr, integral_neg] at h
  linarith

open GaloisReciprocity

variable {S : Static} {A : Alphabet} {C : Climate S} (hc : C.Valid)
include hc

theorem climate_law (F : S.Flag A) (h : F ∈ Set.range C.embed) :
    F.law = gaussianReal 0 (dist F 0 ^ 2).toNNReal := by
  obtain ⟨x, rfl⟩ := h
  rw [← pairing_self, Score2.pairing_eq, ← (hc.gaussianPair x x).map_fst,
    ← Score.law_pairGrid]
  exact ((C.embed x).realizes_fst (C.embed x)).law

theorem climate_envelope {F : S.Flag A} (h : F ∈ Set.range C.embed)
    {a : ℝ} (ha : 0 < a) (hv : dist F 0 ^ 2 ≤ a^2/16) :
    Envelope F a := by
  have hi (r) : F.grid.Realizes (trim r F) (pinch r) :=
    (F.grid.realizes_constant _).sup (F.realizes.inf (F.grid.realizes_constant _))
  constructor
  · rw [Score.mean, climate_law hc F h]
    exact integral_id_gaussianReal
  · nlinarith
  · intro r hr
    rw [(hi r).mean, Score.law_grid, climate_law hc F h]
    exact integral_pinch _ hr
  · intro r hr
    rw [Score2.dist_eq, F.realizes.d2 (hi r), Score.law_grid, climate_law hc F h]
    apply sqrt_pinch ha hr
    rwa [Real.coe_toNNReal _ (sq_nonneg _)]

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC

open GaloisReciprocity

theorem size_prod (t : ℝ) (A D : Alphabet) :
    sizeAt t (A.prod D) = sizeAt t A + sizeAt t D := by
  have he : Nat.card (A.prod D) = Nat.card A * Nat.card D := Nat.card_prod _ _
  rw [sizeAt, he, Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
    mul_add]; rfl

@[simp] theorem size_neg (t : ℝ) (A : Alphabet) : sizeAt (-t) A = sizeAt t A := by
  simp [sizeAt]

variable {S : Static} {C : Climate S}

section

variable {A D : Alphabet}

theorem tag_envelope (hc : C.Valid) (p : Port D A) {t a : ℝ} (ha : 0 < a)
    (h : sizeAt t D ≤ a^2/16) : Envelope (C.tag p t) a :=
  climate_envelope hc (by rw [hc.tag_eq]; exact Set.mem_range_self _) ha
    (by rw [← pairing_self, tag_energy hc]; exact h)

theorem tag_mean (hc : C.Valid) (p : Port D A) (t : ℝ) : (C.tag p t).mean = 0 := by
  rw [Score.mean, hc.tag_eq, climate_law hc _ (Set.mem_range_self _)]
  exact ProbabilityTheory.integral_id_gaussianReal

end

namespace Recipe

variable {G I : Type} [Fintype I]

/-- Budget conditions on a recipe. -/
structure Accord (R : Recipe G I) (B : ℝ) : Prop where
  pos : 0 < B
  theta : 0 < R.theta
  theta_le : R.theta ≤ 1
  unit : sizeAt R.theta R.V = 1
  min_hot : 1 ≤ sizeAt R.theta R.Hot
  max_hot : 2 * sizeAt R.theta R.Hot + 1 ≤ B^2/16
  divides (i) : R.L i ∣ R.Q
  sensor (i) : R.quota i ≤ 2 / Fintype.card I

namespace Accord

variable {R : Recipe G I} {B : ℝ} (h : R.Accord B)
include h

theorem hot : sizeAt R.theta R.Hot ≤ B^2/16 := by linarith [h.min_hot, h.max_hot]

theorem core : sizeAt R.theta R.stock.core ≤ B^2/16 := by
  change sizeAt R.theta (R.Hot.prod (R.Hot.prod R.V)) ≤ _
  rw [size_prod, size_prod, h.unit]
  linarith [h.max_hot]

theorem card_size (i : I) : R.quota i ≤ (10 / √(Fintype.card I))^2/16 := by
  have hpos : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  apply (h.sensor i).trans
  rw [div_pow, Real.sq_sqrt hpos.le]
  field_simp; norm_num

variable (hc : C.Valid)
include hc

theorem sensor_envelope {A : Alphabet} (i : I) (p : Port (R.Cell i) A) :
    Envelope (S.run p (R.ringlet C i)) (10 / √(Fintype.card I)) := by
  have hpos : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  apply climate_envelope hc _ (by positivity)
  · rw [← S.run_zero p, Rack.dist_run]
    exact (R.ringlet_bound i hc (h.divides i) h.theta.le).trans (h.card_size i)
  · rw [ringlet, run_resonant]
    exact resonant_mem hc ..

theorem frame [EN.PredictionResults] : R.Frame C B where
  theta_pos := h.theta
  theta_le := h.theta_le
  hot := h.min_hot
  core := h.core.trans (by nlinarith [sq_nonneg B])
  y_hot i g := by
    rw [Nat.card_eq_fintype_card]
    apply le_trans _ (R.y_hot i hc (h.divides i) h.theta.le g)
    have hs : 0 ≤ (1:ℝ) / Fintype.card I := by positivity
    linear_combination (3/2) * h.sensor i + 7 * hs

theorem sound {δ : ℝ} (hi : ∀ r : ℝ, 0 ≤ r →
    (R.palette C).Inverts r (δ + 10 * Real.exp (-((r * √(Fintype.card I) / 10)^2)))) :
    (R.palette C).Sound B δ where
  env_x g := tag_envelope hc (R.word g) (by norm_num)
    (by rw [size_neg, h.unit]; norm_num)
  unit_x g := by
    change dist (C.tag (R.word g) (-R.theta)) 0 = 1
    rw [← Real.sqrt_sq dist_nonneg, ← pairing_self, tag_energy hc, size_neg, h.unit,
      Real.sqrt_one]
  x_law g k := (S.law_run _ _).trans (S.law_run _ _).symm

  env_k g := tag_envelope hc (R.rod g) h.pos h.hot
  env_k' := tag_envelope hc R.pin h.pos h.hot
  env_cold := by
    change Envelope (C.thermal R.stock.core (-R.theta)) _
    rw [← C.tag_refl]
    exact tag_envelope hc _ h.pos (by rw [size_neg]; exact h.core)
  opp := by
    change C.thermal R.stock.core (-R.theta) + C.thermal R.stock.core R.theta = 0
    rw [← hc.thermal_add, neg_add_cancel, hc.thermal_zero]
  cold_x g := by
    rw [← Score2.pairing_eq]
    change pairing (C.tag (R.word g) (-R.theta)) (C.thermal _ (-R.theta)) = 1
    rw [hc.pairing_tag_thermal, neg_mul_neg, ← pow_two]
    exact h.unit
  env_y i g := by
    rw [palette_y_eq]
    exact h.sensor_envelope hc ..
  y_law := R.palette_y_law C
  k_law g k := (S.law_run _ _).trans (S.law_run _ _).symm
  latch_x := R.palette_latch_x hc h.theta.le
  latch_zero := R.palette_latch_zero hc h.theta.le
  x_k := R.palette_x_k hc h.theta.le
  y_k := R.palette_y_k hc h.theta.le
  compatible := R.palette_compatible hc h.theta.le
  inverts := hi

end Accord

end Recipe
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC

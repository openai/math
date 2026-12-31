module

public import OAI.NumberTheory.Langlands.Mix

/-!
# Translation on a Gaussian leaf

The second moment of the change-of-density relative to the expected
scale, restricted to a tail event on the total, can be expressed by
three total tails directly. Mills' bound then gives the result.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.ScaleProof

open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology

private theorem quad {x y z f g : ℝ} (hx : 0 < x) (h : x * z = y ^ 2)
    (hf : 0 ≤ f) (hg : f ≤ g) (B u : ℝ) :
    2 * u * (y * f - B * (x * f)) ≤ z * g - 2 * B * (y * g) + (B ^ 2 + u ^ 2) * (x * g) := by
  apply le_of_mul_le_mul_left _ hx
  have : 0 ≤ ((y - B * x) ^ 2 + (u * x) ^ 2) * (g - f) :=
    mul_nonneg (by positivity) (by linarith)
  linear_combination this + mul_nonneg (sq_nonneg (y - B * x - u * x)) hf - g * h

private theorem point (a : NNReal) (y t : ℝ) :
    gaussianPDFReal 0 a y * (exp (t ^ 2 / a) * gaussianPDFReal (-(2 * t)) a y) =
      gaussianPDFReal (-t) a y ^ 2 := by
  unfold gaussianPDFReal
  rw [mul_pow, ← exp_nat_mul]
  have eq : (2:ℝ) * (- (y - -t) ^ 2 / (2 * a)) =
      - (y - 0) ^ 2 / (2 * a) + (t ^ 2 / a + - (y - -(2 * t)) ^ 2 / (2 * a)) := by ring
  rw [Nat.cast_ofNat, eq, exp_add, exp_add]
  ring

private theorem moment {a : NNReal} (ha : a ≠ 0)
    {f g : ℝ → ℝ} (mf : Measurable f) (mg : Monotone g)
    (hf : ∀ y, 0 ≤ f y) (hg : ∀ y, f y ≤ g y) {T} (ht : ∀ y, g y ≤ T)
    (t B u : ℝ) :
    2 * u * ((∫ y, f (y - t) ∂gaussianReal 0 a) - B * ∫ y, f y ∂gaussianReal 0 a) ≤
      exp (t ^ 2 / a) * (∫ y, g y ∂gaussianReal (-(2 * t)) a)
        - 2 * B * (∫ y, g y ∂gaussianReal (-t) a)
        + (B ^ 2 + u ^ 2) * ∫ y, g y ∂gaussianReal 0 a := by
  have fi {k : ℝ → ℝ} (mk : Measurable k) (l : ∀ y, 0 ≤ k y) (r : ∀ y, k y ≤ T) (s : ℝ) :
      Integrable (fun y => gaussianPDFReal s a y * k y) := by
    refine ((integrable_gaussianPDFReal s a).mul_const T).mono'
      ((integrable_gaussianPDFReal s a).1.mul mk.aestronglyMeasurable) ?_
    filter_upwards with y
    rw [norm_of_nonneg (mul_nonneg (gaussianPDFReal_pos s a y ha).le (l y))]
    exact mul_le_mul_of_nonneg_left (r y) (gaussianPDFReal_pos s a y ha).le
  have if' := fi mf hf (fun y => (hg y).trans (ht y))
  have ig := fi mg.measurable (fun y => (hf y).trans (hg y)) ht
  have sub := integral_map (μ := gaussianReal 0 a)
    (measurable_id.sub_const t).aemeasurable mf.aestronglyMeasurable
  simp only [id_eq, gaussianReal_map_sub_const, zero_sub] at sub
  rw [← sub]
  simp only [integral_gaussianReal_eq_integral_smul ha, smul_eq_mul, ← integral_const_mul]
  rw [← integral_sub (if' _) ((if' _).const_mul _), ← integral_const_mul,
    ← integral_sub ((ig _).const_mul _) ((ig _).const_mul _),
    ← integral_add]
  case hf => exact ((ig _).const_mul _).sub ((ig _).const_mul _)
  case hg => exact (ig _).const_mul _
  apply integral_mono
  · exact ((if' _).sub ((if' _).const_mul _)).const_mul _
  · exact (((ig _).const_mul _).sub ((ig _).const_mul _)).add ((ig _).const_mul _)
  intro y
  have h := quad (gaussianPDFReal_pos 0 a y ha) (point a y t) (hf y) (hg y) B u
  rw [mul_assoc (exp _)] at h
  exact h

variable (m : Micro) (c : ℝ)

public theorem total {a b : NNReal} (h : (a:ℝ) + b = m.peak ^ 2) (s : ℝ) :
    (∫ y, (gaussianReal 0 b).real (Set.Ici (m.peak ^ 2 - c - y)) ∂gaussianReal (-s) a) =
      m.leafTail (s - c) := by
  let v := m.peak ^ 2 - c
  let D := Set.Ici v
  have hD : MeasurableSet D := measurableSet_Ici
  have ab : a + b = (m.peak ^ 2).toNNReal :=
    NNReal.eq (by rw [NNReal.coe_add, h, Real.coe_toNNReal _ (sq_nonneg _)])
  have key : Measure.map (fun z : ℝ × ℝ => z.1 + z.2)
      ((gaussianReal (-s) a).prod (gaussianReal 0 b)) =
      (gaussianReal 0 (m.peak ^ 2).toNNReal).map (· - s) := by
    rw [gaussianReal_map_sub_const, ← ab, zero_sub]
    have h' := gaussianReal_conv_gaussianReal (m₁ := -s) (m₂ := 0) (v₁ := a) (v₂ := b)
    rw [add_zero] at h'
    exact h'
  have pre (y : ℝ) :
      Prod.mk y ⁻¹' ((fun z : ℝ × ℝ => z.1 + z.2) ⁻¹' D) = Set.Ici (m.peak ^ 2 - c - y) := by
    ext
    simp only [Set.mem_preimage, D, v, Set.mem_Ici]
    constructor <;> intro <;> linarith
  have pre' : (· - s) ⁻¹' D = Set.Ici (m.peak ^ 2 + (s - c)) := by
    ext
    simp only [Set.mem_preimage, D, v, Set.mem_Ici]
    constructor <;> intro <;> linarith
  unfold Micro.leafTail Measure.real
  rw [integral_toReal, ← pre', ← Measure.map_apply (by fun_prop) hD,
    ← key, Measure.map_apply (by fun_prop) hD, Measure.prod_apply (hD.preimage (by fun_prop))]
  · simp_rw [pre]
  · apply Monotone.measurable _ |>.aemeasurable
    exact fun _ _ e => measure_mono (Set.Ici_subset_Ici.mpr (sub_le_sub_left e _))
  · exact Eventually.of_forall fun _ => measure_lt_top _ _

/-- A uniform coefficient estimate; h trades squared error for absolute error. -/
private theorem coeff {δ : ℝ} (hd : 0 < δ) :
    ∃ h : ℝ, 0 < h ∧
      ∀ᶠ m in comap Micro.M atTop, ∀ (a t : ℝ), m.peak ≤ a → |t| ≤ c →
        exp (t ^ 2 / a) * m.leafTail (2 * t - c) - 2 * exp (-t) * m.leafTail (t - c) +
            (exp (-t) ^ 2 + h ^ 2) * m.leafTail (0 - c) ≤
          (2 * h * δ) * m.leafTail 0 := by
  let C := exp c
  have Cp : 0 < C := exp_pos _
  let h := δ / C
  have hp : 0 < h := by unfold h; positivity
  let F (x : ℝ) := exp (c ^ 2 * x) * (1 + x) - 2 * (1 - x) + (1 + x)
  let G (x : ℝ) := C * (C ^ 2 * F x + h ^ 2 * (1 + x))
  let L (x : ℝ) := 2 * h * δ * (1 - x)
  have contG : Continuous G := by unfold G F; fun_prop
  have contL : Continuous L := by unfold L; fun_prop
  have at0 : G 0 < L 0 := by
    have n : F 0 = 0 := by unfold F; norm_num
    have e : C * h = δ := by unfold h; field_simp
    unfold G L
    rw [n, mul_zero, zero_add, add_zero, mul_one, sq, ← mul_assoc, e]
    nlinarith
  have peak : Tendsto Micro.peak (comap Micro.M atTop) atTop := by
    exact tendsto_atTop_mono (fun m => le_mul_of_one_le_right m.M_pos.le
      (one_le_pow₀ m.lg_gt.le)) tendsto_comap
  refine ⟨h, hp, ?_⟩
  filter_upwards [peak.inv_tendsto_atTop.eventually
    (show ∀ᶠ x in 𝓝 0, G x < L x from (isOpen_lt contG contL).mem_nhds at0),
    Micro.mills (3 * c)] with m gl mills a t pa tc
  let x := m.peak⁻¹
  change G x < L x at gl
  let B := exp (-t)
  have Bp : 0 < B := exp_pos _
  have xp : 0 < x := inv_pos.mpr m.peak_pos
  have pp : 0 < m.tail := by positivity
  obtain ⟨l, r⟩ := abs_le.mp tc
  have bc : B ≤ C := exp_le_exp.mpr (by linarith)
  have e1 : exp (t ^ 2 / a) ≤ exp (c ^ 2 * x) := by
    apply exp_le_exp.mpr
    rw [div_eq_mul_inv]
    exact mul_le_mul (sq_le_sq.mpr (tc.trans (le_abs_self _)))
      (inv_anti₀ m.peak_pos pa)
      (inv_nonneg.mpr (m.peak_pos.le.trans pa)) (sq_nonneg _)
  have fp : 0 ≤ F x := by
    unfold F
    have : 1 ≤ exp (c ^ 2 * x) := one_le_exp_iff.mpr (by positivity)
    nlinarith
  have ub (s : ℝ) (hs : |s| ≤ 3 * c) :
      m.leafTail s ≤ m.tail * exp (-s) * (1 + x) := by
    unfold x
    linarith [(abs_le.mp (mills s hs)).2]
  have lb (s : ℝ) (hs : |s| ≤ 3 * c) :
      m.tail * exp (-s) * (1 - x) ≤ m.leafTail s := by
    unfold x
    linarith [(abs_le.mp (mills s hs)).1]
  have b2 := ub (2 * t - c) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have b1 := lb (t - c) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have b0 := ub (0 - c) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have endp := lb 0 (abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [show -(2 * t - c) = -t + -t + c by ring, exp_add, exp_add] at b2
  rw [show -(t - c) = -t + c by ring, exp_add] at b1
  rw [show -(0 - c) = c by ring] at b0
  rw [neg_zero, exp_zero, mul_one] at endp
  calc
    _ ≤ _ := add_le_add (sub_le_sub
      (mul_le_mul e1 b2 (by positivity) (exp_pos _).le)
      (mul_le_mul_of_nonneg_left b1 (show 0 ≤ 2 * B by positivity)))
      (mul_le_mul_of_nonneg_left b0 (show 0 ≤ B ^ 2 + h ^ 2 by positivity))
    _ = m.tail * (C * (B ^ 2 * F x + h ^ 2 * (1 + x))) := by unfold F B C; ring
    _ ≤ m.tail * G x := by unfold G; gcongr
    _ ≤ m.tail * L x := mul_le_mul_of_nonneg_left gl.le pp.le
    _ = 2 * h * δ * (m.tail * (1 - x)) := by unfold L; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left endp (by positivity)

/-- Also for measurable tests. -/
public theorem eventual (c : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ m in comap Micro.M atTop,
      ∀ {a b : NNReal}, m.peak ≤ (a : ℝ) → (a : ℝ) + (b : ℝ) = m.peak ^ 2 →
      ∀ {T : ℝ}, 0 ≤ T → ∀ {f : ℝ → ℝ}, Measurable f → (∀ y, 0 ≤ f y) →
        (∀ y, f y ≤ T * (gaussianReal 0 b).real (Set.Ici (m.peak ^ 2 - c - y))) →
          ∀ {t : ℝ}, |t| ≤ c →
            |(∫ y, f (y - t) ∂gaussianReal 0 a) -
               exp (-t) * ∫ y, f y ∂gaussianReal 0 a| ≤ δ * T * m.leafTail 0 := by
    obtain ⟨h, hp, he⟩ := coeff c hd
    filter_upwards [he] with m hm a b pa ab T hT f mf hf hg t ht
    let g (y : ℝ) := T * (gaussianReal 0 b).real (Set.Ici (m.peak ^ 2 - c - y))
    have mg : Monotone g := fun _ _ e =>
      mul_le_mul_of_nonneg_left
        (measureReal_mono (Set.Ici_subset_Ici.mpr (sub_le_sub_left e _))) hT
    have gt (y) : g y ≤ T :=
      (mul_le_mul_of_nonneg_left measureReal_le_one hT).trans_eq (mul_one _)
    have ha : a ≠ 0 := by exact_mod_cast (m.peak_pos.trans_le pa).ne'
    let z := (∫ y, f (y - t) ∂gaussianReal 0 a) - exp (-t) * ∫ y, f y ∂gaussianReal 0 a
    have eq (s : ℝ) : ∫ y, g y ∂gaussianReal (-s) a = T * m.leafTail (s - c) := by
      unfold g
      rw [integral_const_mul, total m c ab]
    have eq0 := eq 0
    rw [neg_zero] at eq0
    have main (u : ℝ) (hu : u ^ 2 = h ^ 2) : 2 * u * z ≤ 2 * h * (δ * T * m.leafTail 0) := by
      refine (moment ha mf mg hf hg gt t _ u).trans ?_
      rw [eq, eq, eq0, hu]
      linear_combination T * (hm a t pa ht)
    apply le_of_mul_le_mul_left _ (show 0 < 2 * h by positivity)
    change 2 * h * |z| ≤ _
    rcases le_total 0 z with hz|hz
    · rw [abs_of_nonneg hz]
      exact main h rfl
    · rw [abs_of_nonpos hz, mul_neg, ← neg_mul, ← mul_neg]
      exact main _ (neg_sq _)

public theorem api : ScaleScoreAPI where
  eventual c {δ} hd := by
    filter_upwards [eventual c hd] with m hm a b pa ab T hT f mf
    exact hm pa ab hT mf.measurable

end OAI.NumberTheory.Langlands.LatticeModifications.ScaleProof

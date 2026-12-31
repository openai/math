module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.StrongLaw

/-!
# IID normal sequences

Characterize by linear combinations. Uniform L¹ empirical error bound for squares.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd


open ProbabilityTheory WithLp
open scoped NNReal

namespace Trials

noncomputable def iid (ι : Type) (v : ℝ≥0) :=
  Measure.infinitePi (fun _ : ι => gaussianReal 0 v)

variable {ι Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {v : ℝ≥0}

instance : IsProbabilityMeasure (iid ι v) := by unfold iid; infer_instance

theorem law_normals [IsFiniteMeasure μ] {X : Ω → ι → ℝ} (hX : Measurable X)
    (h : ∀ s : Finset ι, ∀ a : ι → ℝ, μ.map (fun w => ∑ i ∈ s, a i * X w i) =
      gaussianReal 0 (∑ i ∈ s, (a i)^2 * (v : ℝ)).toNNReal) :
    μ.map X = iid ι v := by
  classical
  refine IsProjectiveLimit.unique ?_ (Measure.isProjectiveLimit_infinitePi _)
  intro s
  refine charFun_eq_pi_iff.mp fun t => ?_
  let a (i : ι) := if h : i ∈ s then t.ofLp ⟨i,h⟩ else 0
  have ha (i : s) : a i = t.ofLp i := dite_eq_left i.prop
  let g (w : Ω) := ∑ i ∈ s, a i * X w i
  have heg :
      charFun ((((μ.map X).map s.restrict).map (toLp 2))) t = charFun (μ.map g) 1 := by
    have mg : Measurable g := by unfold g; fun_prop
    have mr : Measurable (s.restrict (π := fun _ => ℝ)) := by fun_prop
    have mt : Measurable (toLp 2 (V := s → ℝ)) := by rw [← MeasurableEquiv.coe_toLp]; fun_prop
    rw [Measure.map_map mr hX, Measure.map_map mt (mr.comp hX), charFun_apply_real,
        integral_map mg.aemeasurable (by fun_prop), charFun,
        integral_map (mt.comp (mr.comp hX)).aemeasurable (by fun_prop)]
    congr 1
    ext1 w
    simp [PiLp.inner_apply, g, ← s.sum_attach (fun i => a i * X w i), ha]
  rw [heg, h]
  have hv : 0 ≤ ∑ i ∈ s, (a i)^2 * (v : ℝ) := by positivity
  rw [charFun_gaussianReal, Real.coe_toNNReal _ hv,
    ← s.sum_attach (fun i => (a i)^2 * (v : ℝ))]
  simp [charFun_gaussianReal, ← Complex.exp_sum, ha, Finset.sum_neg_distrib,
    Finset.sum_div, mul_comm]

theorem eval_iid (i : ι) :
    MeasurePreserving (fun x => x i) (iid ι v) (gaussianReal 0 v) :=
  measurePreserving_eval_infinitePi ..

theorem memLp_normal {Z : Ω → ℝ}
    (h : MeasurePreserving Z μ (gaussianReal 0 v)) :
    MemLp Z 2 μ := by
  simpa using (memLp_id_gaussianReal 2).comp_measurePreserving h

theorem second_normal {Z : Ω → ℝ}
    (h : MeasurePreserving Z μ (gaussianReal 0 v)) :
    ∫ x, (Z x)^2 ∂μ = v := by
  have hv := variance_id_gaussianReal (μ := 0) (v := v)
  rw [variance_of_integral_eq_zero (by fun_prop) (by simp)] at hv
  rw [← hv, ← h.map_eq, integral_map h.measurable.aemeasurable (by fun_prop)]
  rfl

def err (v : ℝ≥0) (n : ℕ) :=
  ∫ x, ‖(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (x i)^2 - v‖ ∂(iid ℕ v)

theorem err_nonneg (v : ℝ≥0) (n : ℕ) : 0 ≤ err v n :=
  integral_nonneg fun _ => norm_nonneg _

theorem err_limit (v : ℝ≥0) : Tendsto (err v) atTop (𝓝 0) := by
  let X (i : ℕ) (x : ℕ → ℝ) := (x i)^2
  have hind : iIndepFun X (iid ℕ v) :=
    iIndepFun_infinitePi (X := fun i t => t^2) (fun _ => by fun_prop)
  have hz : MemLp (X 0) 1 (iid ℕ v) :=
    memLp_one_iff_integrable.mpr (memLp_normal (eval_iid 0)).integrable_sq
  have hi (i : ℕ) : IdentDistrib (X i) (X 0) (iid ℕ v) (iid ℕ v) := by
    have h : IdentDistrib (fun x => x i) (fun x => x 0) (iid ℕ v) (iid ℕ v) :=
      ⟨(measurable_pi_apply _).aemeasurable, (measurable_pi_apply _).aemeasurable,
        (eval_iid i).map_eq.trans (eval_iid _).map_eq.symm⟩
    exact h.comp (u := fun t => t^2) (by fun_prop)
  have ht := (ENNReal.tendsto_toReal (by simp)).comp (strong_law_Lp le_rfl
    (by simp) X hz (fun _ _ => hind.indepFun) hi)
  rw [ENNReal.toReal_zero] at ht
  have e : ∫ x, X 0 x ∂(iid ℕ v) = v := second_normal (eval_iid 0)
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  rw [Function.comp_apply, e, eLpNorm_one_eq_lintegral_enorm, err,
    integral_norm_eq_lintegral_enorm (Measurable.aestronglyMeasurable (by fun_prop))]
  · rfl
  · apply Measurable.aestronglyMeasurable
    unfold X
    fun_prop

theorem err_scale (n : ℕ) : err v n = v * err 1 n := by
  let c := Real.sqrt v
  have hc : c^2 = v := Real.sq_sqrt v.coe_nonneg
  have hmap : (iid ℕ 1).map (fun x i => c * x i) = iid ℕ v := by
    unfold iid
    have e : ∀ h : 0 ≤ c^2, NNReal.mk (c^2) h = v := fun _ => Subtype.ext hc
    rw [Measure.infinitePi_map_pi (f := fun i t => c * t) _ (by intros; fun_prop)]
    simp [gaussianReal_map_const_mul, e]
  rw [err, err, ← hmap, integral_map (Measurable.aemeasurable (by fun_prop))
    (Measurable.aestronglyMeasurable (by fun_prop)), ← integral_const_mul]
  congr 1
  ext x
  rw [show (v : ℝ) * ‖_‖ = ‖(v : ℝ) * ((n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, (x i)^2 - (1 : ℝ≥0))‖ from by simp [norm_mul]]
  simp only [mul_pow, hc, ← Finset.mul_sum, NNReal.coe_one]
  congr 1
  ring

/-! ## Error bookkeeping for complex linear combinations -/

def residual (n : ℕ) (x : ℕ → ℂ) (a : ℂ) :=
  (n : ℂ)⁻¹ * ∑ i ∈ Finset.range n, x i - a

structure Calibre (μ : Measure Ω) (X : Ω → ℕ → ℂ) (a : ℂ) (M : ℝ) : Prop where
  integrable (i) : Integrable (fun w => X w i) μ
  mean (i) : ∫ w, X w i ∂μ = a
  error (n) : ∫ w, ‖residual n (X w) a‖ ∂μ ≤ M * err 1 n

namespace Calibre

variable {X Y : Ω → ℕ → ℂ} {a b : ℂ} {M N : ℝ}

theorem widen (h : Calibre μ X a M) (le : M ≤ N) : Calibre μ X a N where
  integrable := h.integrable
  mean := h.mean
  error n := (h.error n).trans (mul_le_mul_of_nonneg_right le (err_nonneg ..))

theorem res_integrable [IsFiniteMeasure μ] (h : Calibre μ X a M) (n : ℕ) :
    Integrable (fun w => residual n (X w) a) μ :=
  ((integrable_finsetSum _ fun i _ => h.integrable i).const_mul _).sub (integrable_const _)

theorem add [IsFiniteMeasure μ] (h : Calibre μ X a M) (k : Calibre μ Y b N) :
    Calibre μ (fun w i => X w i + Y w i) (a+b) (M+N) where
  integrable i := (h.integrable i).add (k.integrable i)
  mean i := by rw [integral_add (h.integrable i) (k.integrable i), h.mean, k.mean]
  error n := by
    have e (w) : residual n (fun i => X w i + Y w i) (a+b) =
        residual n (X w) a + residual n (Y w) b := by
      simp only [residual, Finset.sum_add_distrib]
      ring
    simp_rw [e]
    rw [add_mul]
    refine le_trans ?_ (add_le_add (h.error n) (k.error n))
    rw [← integral_add (h.res_integrable n).norm (k.res_integrable n).norm]
    exact integral_mono ((h.res_integrable n).add (k.res_integrable n)).norm
      ((h.res_integrable n).norm.add (k.res_integrable n).norm) (fun _ => norm_add_le ..)

theorem scale (h : Calibre μ X a M) (c : ℂ) :
    Calibre μ (fun w i => c * X w i) (c * a) (‖c‖*M) where
  integrable i := (h.integrable i).const_mul _
  mean i := by rw [integral_const_mul, h.mean]
  error n := by
    have e (w) : residual n (fun i => c * X w i) (c*a) =
        c * residual n (X w) a := by
      simp only [residual, ← Finset.mul_sum]
      ring
    simp_rw [e, norm_mul]
    rw [integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.error n) (norm_nonneg _)

theorem sub [IsFiniteMeasure μ] (h : Calibre μ X a M) (k : Calibre μ Y b N) :
    Calibre μ (fun w i => X w i - Y w i) (a-b) (M+N) := by
  simpa [sub_eq_add_neg] using h.add (k.scale (-1))

theorem square {Z : Ω → ℕ → ℝ} (h : MeasurePreserving Z μ (iid ℕ v)) :
    Calibre μ (fun w i => (((Z w i)^2 : ℝ) : ℂ)) (v : ℝ) (v : ℝ) := by
  have hev (i) : MeasurePreserving (fun w => Z w i) μ (gaussianReal 0 v) :=
    (eval_iid i).comp h
  refine ⟨fun i => (memLp_normal (hev i)).integrable_sq.ofReal, fun i => ?_, fun n => ?_⟩
  · rw [integral_complex_ofReal, second_normal (hev i)]
  · rw [← err_scale, err, ← h.map_eq, integral_map h.measurable.aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))]
    apply le_of_eq
    congr 1
    ext w
    rw [← Complex.norm_real]
    simp [residual]

theorem accurate [IsFiniteMeasure μ] (h : Calibre μ X a M) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : M * err 1 n ≤ ε * ε) : μ.real {w | ε < ‖residual n (X w) a‖} ≤ ε := by
  refine le_trans (measureReal_mono (s₂ := {w | ε ≤ ‖residual n (X w) a‖})
    fun w h => show ε ≤ ‖residual n (X w) a‖ from le_of_lt h) ?_
  exact le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun w => norm_nonneg _) (h.res_integrable n).norm ε).trans
      ((h.error n).trans hn)) hε

theorem map {Ω' : Type} [MeasurableSpace Ω'] {F : Ω → Ω'} {X : Ω' → ℕ → ℂ}
    (h : Calibre μ (fun w => X (F w)) a M) (hF : Measurable F) (hX : Measurable X) :
    Calibre (μ.map F) X a M where
  integrable i := (integrable_map_measure
    ((measurable_pi_apply i).comp hX).aestronglyMeasurable hF.aemeasurable).mpr (h.integrable i)
  mean i := (integral_map hF.aemeasurable ((measurable_pi_apply i).comp
    hX).aestronglyMeasurable).trans (h.mean i)
  error n := by
    rw [integral_map hF.aemeasurable
      (Measurable.aestronglyMeasurable (by unfold residual; fun_prop))]
    exact h.error n

end Calibre
end Trials
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

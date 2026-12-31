module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Flag
import OAI.MeasureTheory.Langlands.AddsTo
import OAI.NumberTheory.Langlands.Score.GapIntegral

/-!
# Thin families of beams

A bound on rank stretch, for transmissions to many screens at once.
`Balanced`: near unit stretch and mass. Basic inequalities including
`d1` and aggregate law bound.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Beam

open _root_.MeasureTheory

variable {S : Static} {X : Screen S} {ι : Type*} [Fintype ι] {Y : ι → Screen S}

/-- Upper rank stretch. -/
structure Thin (b : ∀ i, Beam X (Y i)) (w : ι → ℝ) (c : ℝ) : Prop where
  nonneg (i) : 0 ≤ w i
  c_nonneg : 0 ≤ c
  bound {A} {x y : X.Cut A} (h : x ≤ y) :
    (∑ i, w i * (rk ((b i).cut y) - rk ((b i).cut x))) ≤ c * (rk y - rk x)

/-- Approximately balanced aggregate rank increments. -/
structure Balanced (b : ∀ i, Beam X (Y i)) (w : ι → ℝ) (δ : ℝ) : Prop
    extends Thin b w (1+δ) where
  δ_nonneg : 0 ≤ δ
  lower : X.rank - δ ≤ ∑ i, w i * (Y i).rank

/-- Residual after transmission. Nonnegative and monotone for thin families. -/
@[expose] def residual (b : ∀ i, Beam X (Y i)) (w : ι → ℝ) (c : ℝ)
    {A} (x : X.Cut A) : ℝ :=
  c * rk x - ∑ i, w i * rk ((b i).cut x)

variable (b : ∀ i, Beam X (Y i)) (w : ι → ℝ) (c : ℝ) {A : Alphabet}

@[simp] theorem residual_bot : residual b w c (⊥ : X.Cut A) = 0 := by
  simp [residual]

@[simp] theorem residual_top :
    residual b w c (⊤ : X.Cut A) = c * X.rank - ∑ i, w i * (Y i).rank := by
  simp [residual]

theorem continuous_residual [MetricSpace (X.Cut A)] [RankMetric (X.Cut A)] :
    Continuous (residual b w c (A := A)) := by
  refine (continuous_const.mul continuous_rk).sub (continuous_finsetSum _ ?_)
  intro i _
  let := Ranked.metricSpace ((Y i).Cut A)
  exact continuous_const.mul (continuous_rk.comp ((b i).lip A).continuous)

theorem residual_gap (x y : X.Cut A) :
    residual b w c x - residual b w c (x ⊓ y) =
      c * gap x y - (∑ i, w i * gap ((b i).cut x) ((b i).cut y)) -
      ∑ i, w i * (b i).gain x y := by
  simp only [residual, gap, gain, mul_sub, Finset.sum_sub_distrib]
  ring

variable {b w c} {δ : ℝ}

namespace Thin

open MeasureTheory.Langlands

variable (h : Thin b w c)
include h

theorem monotone : Monotone (residual b w c (A := A)) := by
  intro x y hxy
  have le := h.bound hxy
  simp only [mul_sub, Finset.sum_sub_distrib] at le
  unfold residual
  linarith

theorem residual_nonneg (x : X.Cut A) : 0 ≤ residual b w c x := by
  simpa using h.monotone (show ⊥ ≤ x from bot_le)

theorem rk_le (x : X.Cut A) : (∑ i, w i * rk ((b i).cut x)) ≤ c * rk x :=
  sub_nonneg.mp (h.residual_nonneg _)

theorem rank_le : (∑ i, w i * (Y i).rank) ≤ c * X.rank := by
  simpa using h.rk_le (⊤ : X.Cut finiteKit.unit)

theorem gap_le (x y : X.Cut A) :
    (∑ i, w i * gap ((b i).cut x) ((b i).cut y)) ≤ c * gap x y := by
  have le := sub_nonneg.mpr (h.monotone (show x ⊓ y ≤ x from inf_le_left))
  rw [residual_gap] at le
  exact sub_nonneg.mp (le_trans (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (h.nonneg _) (gain_nonneg ..)) (sub_nonneg.mp le))

theorem rdist_le (x y : X.Cut A) :
    (∑ i, w i * rdist ((b i).cut x) ((b i).cut y)) ≤ c * rdist x y := by
  simp only [rdist, mul_add, Finset.sum_add_distrib]
  exact add_le_add (h.gap_le ..) (h.gap_le ..)

theorem d1_le (F G : X.Flag A) :
    (∑ i, w i * ((b i).flag F).d1 ((b i).flag G)) ≤ c * F.d1 G := by
  have eq {Z : Screen S} (P Q : Z.Flag A) :
      AddsTo volume (fun t => rdist (P.ge t) (Q.ge t)) (P.d1 Q) :=
    ⟨Score.integrable_rdist_ge P.l2.l1 Q.l2.l1, (Score.d1_eq_integral ..).symm⟩
  exact (AddsTo.finsetSum _ (fun i _ => (eq _ _).const_mul _)).mono
    ((eq F G).const_mul c) (fun t => h.rdist_le ..)

omit h in
private theorem real_sum (μ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] (s : Set ℝ) :
    (∑ i, μ i).real s = ∑ i, (μ i).real s := by
  simp only [Measure.real, Measure.finsetSum_apply,
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]

/-- The aggregate flag law is bounded by `c` times the source law. -/
theorem law_le (F : X.Flag A) :
    (∑ i, (w i).toNNReal • ((b i).flag F).law) ≤ c.toNNReal • F.law := by
  let := Ranked.metricSpace (X.Cut A)
  apply F.toScore.le_measure_of_tail _ h.monotone
    (continuous_residual ..) (residual_bot ..)
  intro t
  rw [measureReal_nnreal_smul_apply, Score.law_real_Ici]
  rw [real_sum]
  simp only [measureReal_nnreal_smul_apply, Score.law_real_Ici, ge_flag,
    Real.coe_toNNReal _ h.c_nonneg, Real.coe_toNNReal _ (h.nonneg _)]
  rfl

theorem law_real_le (F : X.Flag A) (s : Set ℝ) :
    (∑ i, w i * ((b i).flag F).law.real s) ≤ c * F.law.real s := by
  have le : (∑ i, (w i).toNNReal • ((b i).flag F).law).real s ≤ (c.toNNReal • F.law).real s :=
    ENNReal.toReal_mono (measure_ne_top _ _) (h.law_le F s)
  simpa only [real_sum, measureReal_nnreal_smul_apply, Real.coe_toNNReal _ h.c_nonneg,
    Real.coe_toNNReal _ (h.nonneg _)] using le

theorem integral_le (F : X.Flag A) {f : ℝ → ℝ} (hn : ∀ᵐ x ∂F.law, 0 ≤ f x)
    (hf : Integrable f F.law) :
    (∑ i, w i * ∫ x, f x ∂((b i).flag F).law) ≤ c * ∫ x, f x ∂F.law := by
  have hi : Integrable f (c.toNNReal • F.law) := hf.smul_measure_nnreal
  have le := integral_mono_measure (h.law_le F) (Measure.ae_smul_measure hn _) hi
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp
    (hi.mono_measure (h.law_le F)))] at le
  simpa [integral_smul_nnreal_measure, NNReal.smul_def, h.c_nonneg, h.nonneg] using le

end Thin

namespace Balanced

variable (h : Balanced b w δ)
include h

theorem residual_le (x : X.Cut A) : residual b w (1+δ) x ≤ 2*δ := by
  refine (h.toThin.monotone (show x ≤ ⊤ from le_top)).trans ?_
  rw [residual_top]
  linarith [h.lower, mul_le_mul_of_nonneg_left X.rank_le_one h.δ_nonneg]

theorem rk_sub (x : X.Cut A) :
    |(∑ i, w i * rk ((b i).cut x)) - rk x| ≤ 2*δ := by
  have h₁ := h.toThin.rk_le x
  have h₂ := h.residual_le x
  rw [residual] at h₂
  rw [abs_le]
  constructor <;> linarith [h.δ_nonneg, mul_nonneg h.δ_nonneg (rk_nonneg x),
    mul_le_mul_of_nonneg_left (X.rk_le_one x) h.δ_nonneg]

end Balanced

theorem Thin.mono (h : Thin b w c) {d : ℝ} (he : c ≤ d) : Thin b w d :=
  ⟨h.nonneg, h.c_nonneg.trans he,
    fun hxy => (h.bound hxy).trans (mul_le_mul_of_nonneg_right he
      (sub_nonneg.mpr (rk_mono hxy)))⟩

theorem Thin.scale (h : Thin b w c) {d : ℝ} (hd : 0 ≤ d) :
    Thin b (fun i => d * w i) (d*c) := by
  refine ⟨fun i => mul_nonneg hd (h.nonneg i), mul_nonneg hd h.c_nonneg, ?_⟩
  intro A x y hxy
  simp only [mul_assoc, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h.bound hxy) hd

theorem Thin.of_each (hw : ∀ i, 0 ≤ w i) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hb : ∀ i (A : Alphabet), RankBound ((b i).cut (A := A)) (c i)) :
    Thin b w (∑ i, w i * c i) := by
  refine ⟨hw, Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hc i)), ?_⟩
  intro A x y hxy
  simp only [Finset.sum_mul, mul_assoc]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i A hxy) (hw i)

theorem Thin.single {Z : Screen S} {f : Beam X Z} (hc : 0 ≤ c)
    (hb : ∀ A, RankBound (f.cut (A := A)) c) :
    Thin (fun _ : Unit => f) (fun _ => 1) c := by
  refine ⟨fun _ => zero_le_one, hc, ?_⟩
  intro A x y hxy
  simpa using hb A hxy

end OAI.NumberTheory.Langlands.GaloisReciprocity.Beam

module

public import OAI.NumberTheory.Langlands.ScoreSpace
public import OAI.NumberTheory.Langlands.CAT0Defs
public import OAI.NumberTheory.Langlands.GaussianDefs
import OAI.NumberTheory.Langlands.Score2.ScoreGeneration
import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.GaussianPair
import OAI.NumberTheory.Langlands.Gaussian.NonnegComb

/-!
# Gaussian score laws

Threshold costs, distances and pairings are used for replication,
as in P1 and P4. Here: the pairing and metric aspects.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Real

namespace OAI.NumberTheory.Langlands.Score2

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] {x y : Score2 L}

lemma gaussianPair (hg : IsGaussian (x.pairLaw y)) (hx : x.mean = 0) (hy : y.mean = 0) :
    GaussianPair (x.pairLaw y) (dist x 0 ^ 2) (dist y 0 ^ 2) (pairing x y) := by
  have hf := x.realizes_fst y
  have hs := x.realizes_snd y
  rw [hf.mean, Score.law_pairGrid] at hx
  rw [hs.mean, Score.law_pairGrid] at hy
  refine ⟨hg, hx, hy, ?_, ?_, (x.pairing_eq y).symm⟩
  · rw [← pairing_self, pairing_eq, hf.pair hf, Score.law_pairGrid]
    simp only [sq]
  · rw [← pairing_self, pairing_eq, hs.pair hs, Score.law_pairGrid]
    simp only [sq]

lemma pairing_ind_ge (hg : IsGaussian (x.pairLaw y)) (hx : x.mean = 0) (hy : y.mean = 0)
    (s : ℝ) :
    pairing (ind (x.ge s)) y =
    gaussianPDFReal 0 (dist x 0 ^ 2).toNNReal s * pairing x y := by
  have hf := x.realizes_fst y
  have hs := x.realizes_snd y
  rw [pairing_comm, pairing_eq, toScore_ind, ← hf.cut_ge, hs.pair_ind (hf.event_ge s),
    Score.law_pairGrid]
  exact (gaussianPair hg hx hy).threshold s

lemma isGaussian_pairLaw (h : ∀ t : ℝ, 0 < t → t < 1 → IsGaussian (interp x y t).law) :
    IsGaussian (x.pairLaw y) := by
  refine Gaussian.of_pos_pair fun a b ha hb ↦ ?_
  have hne := add_pos ha hb
  let t := b / (a+b)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := (div_lt_one hne).mpr (by linarith)
  have hr := (((x.realizes_fst y).scale (sub_nonneg.mpr ht'.le)).add
    ((x.realizes_snd y).scale ht.le)).law
  have hg := h t ht ht'
  have h₁ : IsGaussian (((interp x y t).law).map ((a+b) * ·)) :=
    isGaussian_map ((a+b) • ContinuousLinearMap.id ℝ ℝ)
  rw [interp_eq _ _ ht.le ht'.le, toScore_add, toScore_scale, toScore_scale, hr,
    Score.law_pairGrid, Measure.map_map (by fun_prop) (by fun_prop)] at h₁
  convert h₁ using 2
  ext
  simp only [Function.comp_apply, t]
  field_simp
  ring

lemma isGaussian_pairLaw_self (hg : IsGaussian x.law) :
    IsGaussian (x.pairLaw x) :=
  isGaussian_pairLaw (fun _ _ _ ↦ by simpa using hg)

lemma isGaussian_law_of_pair (hg : IsGaussian (x.pairLaw y)) : IsGaussian x.law := by
  rw [(x.realizes_fst y).law, Score.law_pairGrid]
  exact isGaussian_map (ContinuousLinearMap.fst ℝ ℝ ℝ)

lemma isGaussian_pairLaw_symm (hg : IsGaussian (x.pairLaw y)) : IsGaussian (y.pairLaw x) := by
  rw [(x.realizes_snd y).pairLaw (x.realizes_fst y), Score.law_pairGrid]
  exact isGaussian_map ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (.fst ..))

lemma rk_top_of_gaussian (hg : IsGaussian x.law) : rk (⊤ : L) = 1 := by
  rw [← x.law_real_univ, probReal_univ]

lemma law_eq_gaussian (hg : IsGaussian x.law) (hx : x.mean = 0) :
    x.law = gaussianReal 0 (dist x 0 ^ 2).toNNReal := by
  rw [(x.realizes_fst x).law, Score.law_pairGrid]
  exact (gaussianPair (isGaussian_pairLaw_self hg) hx hx).map_fst

lemma ge_eq_gt_of_gaussian (hg : IsGaussian x.law) (hx : x.mean = 0)
    (hp : 0 < dist x 0) (s : ℝ) : x.ge s = x.gt s := by
  symm
  rw [← rdist_eq_zero, rdist_of_le (x.gt_le_ge _), ← x.law_real_Ici, ← x.law_real_Ioi]
  have : NullSingletonClass x.law := by
    rw [law_eq_gaussian hg hx]
    exact nullSingletonClass_gaussianReal (by positivity)
  rw [measureReal_def, measureReal_def, measure_congr Ioi_ae_eq_Ici, sub_self]

private lemma pdf_eq (s : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    gaussianPDFReal 0 (u ^ 2).toNNReal s =
    (√(2 * π) * u)⁻¹ * Real.exp (-(s ^ 2) / (2 * u ^ 2)) := by
  rw [gaussianPDFReal, Real.coe_toNNReal _ (sq_nonneg _), Real.sqrt_mul (by positivity),
    Real.sqrt_sq hu, sub_zero]

lemma pdf_le (s : ℝ) {u : ℝ} (hu : 0 < u) :
    gaussianPDFReal 0 (u ^ 2).toNNReal s ≤ u⁻¹ := by
  have h : 1 ≤ √(2 * π) := by
    rw [Real.one_le_sqrt]
    linarith [Real.two_le_pi]
  rw [pdf_eq s hu.le]
  exact (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans
    (by simpa only [one_div] using one_div_le_one_div_of_le hu (le_mul_of_one_le_left hu.le h))

lemma rdist_ge_anti_concentration (hg : IsGaussian x.law) (hx : x.mean = 0)
    (hp : 0 < dist x 0) {s t : ℝ} (h : s ≤ t) :
    rdist (x.ge s) (x.ge t) ≤ (t - s) / dist x 0 := by
  rw [rdist_comm, rdist_of_le (x.ge_antitone h), ← x.law_real_Ici, ← x.law_real_Ici,
    ← measureReal_sdiff (Ici_subset_Ici.mpr h) measurableSet_Ici,
    Ici_sdiff_Ici, measureReal_def, law_eq_gaussian hg hx,
    gaussianReal_apply_eq_integral _ (by positivity), ENNReal.toReal_ofReal
      (integral_nonneg (gaussianPDFReal_nonneg _ _))]

  calc
    _ ≤ ∫ _ in Ico s t, (dist x 0)⁻¹ :=
      setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
        (integrableOn_const measure_Ico_lt_top.ne) measurableSet_Ico (fun a _ ↦ pdf_le a hp)
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr h),
        smul_eq_mul, div_eq_mul_inv]

lemma rdist_ge_upper (hg : IsGaussian x.law) (hx : x.mean = 0)
    (hp : 0 < dist x 0) (y : Score2 L) (s : ℝ) {a : ℝ} (ha : 0 < a) :
    rdist (x.ge s) (y.ge s) ≤ 2*a / dist x 0 + 2 * dist x y / a := by
  have h₁ : s-a ≤ s := by linarith
  have h₂ : s ≤ s+a := by linarith
  have p : gap (x.ge (s+a)) (y.ge s) ≤ dist x y / a := by
    rw [le_div_iff₀ ha]
    simpa [rk_top_of_gaussian hg] using x.gap_ge_mul_le y h₂
  have q : gap (y.ge s) (x.ge (s-a)) ≤ dist x y / a := by
    rw [le_div_iff₀ ha, dist_comm]
    simpa [rk_top_of_gaussian hg] using y.gap_ge_mul_le x h₁
  rw [rdist]
  apply (add_le_add (gap_triangle _ (x.ge (s+a)) _) (gap_triangle _ (x.ge (s-a)) _)).trans
  linear_combination
    (gap_le_rdist _ _).trans (rdist_ge_anti_concentration hg hx hp h₂) + p +
    q + (gap_le_rdist _ _).trans (rdist_ge_anti_concentration hg hx hp h₁)

/-- Indicators at thresholds are at least as far apart as the
density-scaled scores (via polarization on those two rays). -/
lemma dist_pdf_dilate_le (hg : IsGaussian (x.pairLaw y)) (hx : x.mean = 0) (hy : y.mean = 0)
    (s t : ℝ) :
    dist (dilate (gaussianPDFReal 0 (dist x 0 ^ 2).toNNReal s) x)
      (dilate (gaussianPDFReal 0 (dist y 0 ^ 2).toNNReal t) y) ≤
    dist (ind (x.ge s)) (ind (y.ge t)) := by
  let a := gaussianPDFReal 0 (dist x 0 ^ 2).toNNReal s
  let b := gaussianPDFReal 0 (dist y 0 ^ 2).toNNReal t
  have ha : 0 ≤ a := gaussianPDFReal_nonneg ..
  have hb : 0 ≤ b := gaussianPDFReal_nonneg ..
  let u := dilate a x
  let v := dilate b y
  change dist u v ≤ _
  rcases le_or_gt (dist u v) 0 with h|h
  · exact h.trans dist_nonneg
  apply le_of_mul_le_mul_right _ h
  have hg' := isGaussian_pairLaw_symm hg
  have gx := isGaussian_pairLaw_self (isGaussian_law_of_pair hg)
  have gy := isGaussian_pairLaw_self (isGaussian_law_of_pair hg')
  refine le_trans ?_ ((le_abs_self _).trans (pairing_quadrilateral ..))
  rw [← sq, dist_sq_eq, ← pairing_self, ← pairing_self]

  dsimp only [u, v]
  simp only [pairing_dilate _ _ ha, pairing_dilate _ _ hb,
    pairing_dilate_right _ _ ha, pairing_dilate_right _ _ hb]
  rw [pairing_ind_ge gx hx hx, pairing_ind_ge gy hy hy,
    pairing_ind_ge hg hx hy, pairing_ind_ge hg' hy hx, pairing_comm y x]
  dsimp only [a, b]
  exact le_of_eq (by ring)

lemma rdist_ge_zero_lower (hg : IsGaussian (x.pairLaw y))
    (hx : x.mean = 0) (hy : y.mean = 0) (px : 0 < dist x 0) (py : 0 < dist y 0) :
    (1 - pairing x y / (dist x 0 * dist y 0)) / π ≤ rdist (x.ge 0) (y.ge 0) := by
  rw [← sq_dist_ind]
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ dist_nonneg (dist_pdf_dilate_le hg hx hy 0 0) 2)
  rw [dist_sq_eq, dist_dilate_zero _ (gaussianPDFReal_nonneg ..),
    dist_dilate_zero _ (gaussianPDFReal_nonneg ..), pairing_dilate _ _ (gaussianPDFReal_nonneg ..),
    pairing_dilate_right _ _ (gaussianPDFReal_nonneg ..), pdf_eq _ px.le, pdf_eq _ py.le]
  simp only [zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one]
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring

end OAI.NumberTheory.Langlands.Score2

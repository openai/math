module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.Hoeffding
public import OAI.NumberTheory.Langlands.DiffLaw
public import OAI.NumberTheory.Langlands.Score.NormalizedLaw
public import OAI.NumberTheory.Langlands.ScoreCAT

public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Obtaining a Gaussian law for a score difference
-/

@[expose] public section

noncomputable section

open Filter
open ProbabilityTheory MeasureTheory Set

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity

variable {A : Type} [CompleteLattice A] [Ranked A] [CutOK A]

def Normal (X : Score2 A) : Prop :=
  X.nlaw = gaussianReal 0 (X.npair X).toNNReal

private lemma nlaw_scale (X : Score A) {a : ℝ} (ha : 0 ≤ a) :
    (X.scale a).nlaw = X.nlaw.map (a * ·) := by
  rw [Score.nlaw, Score.nlaw, Measure.map_smul _ (by fun_prop), (X.realizes.scale ha).law]
  rfl

lemma Normal.scale {X : Score2 A} (hX : Normal X) {a : ℝ} (ha : 0 ≤ a) :
    Normal (dilate a X) := by
  rw [Normal, Score2.dilate_eq, Score2.toScore_scale, nlaw_scale _ ha,
    show X.nlaw = _ from hX, gaussianReal_map_const_mul, mul_zero,
    Score.npair_scale _ _ ha, Score.scale_npair _ _ ha, ← mul_assoc, ← sq,
    Real.toNNReal_mul (sq_nonneg a)]
  congr 2
  ext
  rw [Real.coe_toNNReal _ (sq_nonneg a)]
  rfl

lemma Normal.zero (h : 0 < rk (⊤ : A)) : Normal (0 : Score2 A) := by
  have := Score.isProbabilityMeasure_nlaw (0 : Score A) h
  rw [← zero_dilate (0 : Score2 A), Normal, Score2.dilate_eq, Score2.toScore_scale,
    Score.npair_scale _ _ le_rfl, zero_mul, nlaw_scale _ le_rfl]
  change Measure.map _ (0 : Score A).nlaw = _
  simp [Measure.map_const]

local notation "γ" => gaussianReal 0 1

private lemma int_prod {μ : Measure (ℝ × ℝ)}
    (hf : μ.map Prod.fst = γ) (hg : μ.map Prod.snd = γ) :
    Integrable (fun x => x.1 * x.2) μ := by
  have m (f : ℝ × ℝ → ℝ) (hm : Measurable f) (he : μ.map f = γ) : MemLp f 2 μ := by
    have : MemLp id 2 (μ.map f) := by rw [he]; exact memLp_id_gaussianReal' _ (by simp)
    exact (memLp_map_measure_iff (by fun_prop) hm.aemeasurable).mp this
  exact (m _ measurable_fst hf).integrable_mul (m _ measurable_snd hg)

private lemma iid_diff :
    ((γ).prod γ).map (fun p => p.1 - p.2) = gaussianReal 0 2 := by
  have h := Measure.map_prod_map γ γ measurable_id measurable_neg
  rw [Measure.map_id, gaussianReal_map_neg, neg_zero] at h
  have hc : (γ).conv γ = gaussianReal 0 2 := by
    rw [gaussianReal_conv_gaussianReal, zero_add]
    norm_num
  rw [← hc, Measure.conv]
  conv_rhs => rw [h]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, sub_eq_add_neg]
  rfl

private lemma iid (h : 0 < rk (⊤ : A)) (X Y : Score A)
    (hX : X.nlaw = γ) (hY : Y.nlaw = γ)
    (hp : X.npair Y = 0)
    (hr : ∀ᵐ a : ℝ × ℝ ∂volume,
      nrk (X.ge a.1) * nrk (Y.ge a.2) ≤ nrk (X.ge a.1 ⊓ Y.ge a.2)) :
    X.npairLaw Y = (γ).prod γ := by
  have hf : (X.npairLaw Y).map Prod.fst = γ := by
    rw [Score.npairLaw, Measure.map_smul _ (by fun_prop), ← hX, Score.nlaw, (X.realizes_fst Y).law,
      Score.law_pairGrid]
  have hg : (X.npairLaw Y).map Prod.snd = γ := by
    rw [Score.npairLaw, Measure.map_smul _ (by fun_prop), ← hY, Score.nlaw, (X.realizes_snd Y).law,
      Score.law_pairGrid]
  have hf' : ((γ).prod γ).map Prod.fst = γ := by simp [Measure.map_fst_prod]
  have hg' : ((γ).prod γ).map Prod.snd = γ := by simp [Measure.map_snd_prod]
  have := Score.isProbabilityMeasure_npairLaw X Y h
  apply Hoeffding.ext (int_prod hf hg) (int_prod hf' hg') (hf.trans hf'.symm) (hg.trans hg'.symm)
  · rw [← Score.npair_eq_integral, hp]
    rw [integral_prod_mul (fun x => x) (fun y => y), integral_id_gaussianReal, zero_mul]
  · filter_upwards [hr] with a ha
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, Score.npairLaw_real_Ici_prod_Ici]
    rw [← Score.nlaw_real_Ici, ← Score.nlaw_real_Ici, hX, hY] at ha
    exact ha

private lemma map_sub_add (Y Z : Score A) :
    ((Z + Y).npairLaw Y).map (fun p => p.1 - p.2) = Z.nlaw := by
  have ry := Z.realizes_snd Y
  have rz := Z.realizes_fst Y
  rw [Score.npairLaw, Measure.map_smul _ (by fun_prop), ← Score.diffLaw, (rz.add ry).diffLaw ry,
    Score.nlaw, rz.law]
  simp

lemma Normal.diff (h : 0 < rk (⊤ : A)) (X Y Z : Score2 A)
    (hX : X.nlaw = γ) (hY : Y.nlaw = γ)
    (hp : X.npair Y = 0) (hv : Z.npair Z = 2)
    (hadd : X = coneAdd Z Y)
    (hr : ∀ᵐ a : ℝ × ℝ ∂volume,
      nrk (X.ge a.1) * nrk (Y.ge a.2) ≤ nrk (X.ge a.1 ⊓ Y.ge a.2)) :
    Normal Z := by
  have hl := iid h X Y hX hY hp hr
  rw [hadd, Score2.coneAdd_eq, Score2.toScore_add] at hl
  rw [Normal, hv, ← map_sub_add Y.toScore Z.toScore, hl, iid_diff]
  norm_num

end OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity

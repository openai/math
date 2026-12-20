module

public import OAI.NumberTheory.ShaAV.MX.Path.Kit
import OAI.NumberTheory.ShaAV.Analytic.Gauss
import OAI.NumberTheory.ShaAV.Disc.Reversion

/-!
# Admissibility is preserved by algebra operations
-/

public section

open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.ShaFiniteness MvPowerSeries

namespace SAV.MX.Path

variable {σ τ : Type} {K : Amb} {f g : MvPowerSeries σ ℂ}

private lemma gauss_combine {f : MvPowerSeries σ ℂ} (A B : Slack)
    (h : ∀ w : World, w.Gauss (fun _ => (A w)⁻¹) f (B w)) :
    ∃ D : Slack, ∀ w : World, w.Gauss (fun _ => (D w)⁻¹) f (D w) :=
  ⟨A ⊔ B, fun w => ((h w).restrict (fun _ => inv_anti₀ (A.pos w)
    (le_max_left _ _))).mono (le_max_right _ _)⟩

private lemma gauss_smaller [Finite σ] {w : World} {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : w.Gauss (fun _ => a⁻¹) f a) (hc : constantCoeff f = 0) :
    w.Gauss (fun _ => (a^2 * b)⁻¹) f b⁻¹ := by
  have ht := h.shrink hc (a := (a*b)⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le ha hb))
  rwa [show (a*b)⁻¹ * a = b⁻¹ by field_simp, show (a*b)⁻¹ * a⁻¹ = (a^2 * b)⁻¹ by field_simp] at ht

private lemma adm_C [NumberField K] {c : ℂ} (hc : c ∈ K) :
    Adm K (C c : MvPowerSeries σ ℂ) where
  mem d := by classical rw [coeff_C]; split <;> simp [hc]
  gauss := by
    obtain ⟨A,hA⟩ := Slack.exists_majorant_v (le_alg K hc)
    exact ⟨A, fun w => (w.gauss_C _ _).mono (hA w)⟩

private lemma adm_X (i : σ) : Adm K (X i) where
  mem d := by classical rw [coeff_X]; split <;> simp
  gauss := ⟨1, fun w => by simpa using w.gauss_X (fun _ => 1) i⟩

private lemma uniform₂ (hf : Adm K f) (hg : Adm K g) :
    ∃ A : Slack, ∀ w : World, w.Gauss (fun _ => (A w)⁻¹) f (A w) ∧
      w.Gauss (fun _ => (A w)⁻¹) g (A w) := by
  obtain ⟨A,hA⟩ := Adm.uniform (K := K) (f := (cond · f g))
    (by rintro (_ | _); exact hg; exact hf)
  exact ⟨A, fun w => ⟨hA w true, hA w false⟩⟩

private lemma adm_add (hf : Adm K f) (hg : Adm K g) : Adm K (f+g) where
  mem d := by rw [map_add]; exact K.add_mem (hf.mem d) (hg.mem d)
  gauss := by
    obtain ⟨A,h⟩ := uniform₂ hf hg
    refine gauss_combine A (Slack.arch 2 * A) fun w => ((h w).1.add (h w).2).mono ?_
    rw [max_self, Slack.mul_apply]
    exact mul_le_mul_of_nonneg_right (Slack.loss_le_arch _ _) (A.nonneg w)

variable [Finite σ]

private lemma adm_mul (hf : Adm K f) (hg : Adm K g) : Adm K (f*g) where
  mem d := by
    classical
    rw [coeff_mul]
    exact K.sum_mem (fun _ _ => K.mul_mem (hf.mem _) (hg.mem _))
  gauss := by
    obtain ⟨A,h⟩ := uniform₂ hf hg
    exact gauss_combine A (A * A) fun w => (h w).1.mul (h w).2

private lemma adm_subst (hf : Adm K f) [Finite τ] {a : σ → MvPowerSeries τ ℂ}
    (hs : HasSubst a) (ha : ∀ i, Adm K (a i)) :
    Adm K (subst a f) where
  mem := PV.Inf.coeff_subst_mem hs (fun i => (ha i).mem) hf.mem
  gauss := by
    have hc (i) : constantCoeff (a i) = 0 := (hs.const_coeff i).eq_zero
    obtain ⟨A,hA⟩ := Adm.uniform ha
    obtain ⟨B,hB⟩ := hf.gauss
    exact gauss_combine (A^2 * B) B fun w => (hB w).subst
      (fun i => gauss_smaller (A.one_le w) (B.one_le w) (hA w i) (hc i))
      (fun _ => inv_pos.mpr (B.pos w)) hc

private lemma adm_inverse [NumberField K] (hf : Adm K f) : Adm K (Ring.inverse f) := by
  by_cases hu : IsUnit f
  swap
  · simpa [Ring.inverse_non_unit _ hu] using adm_C (σ := σ) K.zero_mem
  refine ⟨PV.Inf.coeff_mem_iff_fixed.mpr ?_, ?_⟩
  · intro g hg
    rw [PV.Inf.map_series_inverse, PV.Inf.coeff_mem_iff_fixed.mp hf.mem g hg]
  rw [← series_inv_eq]
  have h : Adm K (f - C (constantCoeff f)) := by
    simpa [sub_eq_add_neg] using adm_add hf (adm_C (K.neg_mem hf.cc))
  obtain ⟨A,hA⟩ := h.gauss
  obtain ⟨B,hB⟩ := Slack.exists_majorant_v (le_alg K (K.inv_mem hf.cc))
  let D := Slack.arch 2 * B
  refine gauss_combine (A^2 * D) D fun w => ?_
  have hs := gauss_smaller (A.one_le w) (D.one_le w) (hA w) (by simp)
  rw [← inv_inv (D w)]
  refine hs.inv_loss (inv_pos.mpr (D.pos w)) ?_
  have hv : 0 < w.v (constantCoeff f) := w.v.pos ((Aug.isUnit_iff _).mp hu)
  have hb := hB w
  rw [map_inv₀] at hb
  rw [← div_eq_mul_inv, div_le_iff₀ (D.pos w), mul_comm, ← div_le_iff₀ hv, div_eq_mul_inv]
  exact mul_le_mul (Slack.loss_le_arch _ _) hb (by positivity) ((Slack.arch 2).nonneg w)

/-- Cost of iterated substitution: a fixed radius loss per step. -/
lemma gauss_sequence {ι : Type} [Finite ι]
    {f : ℕ → ι → MvPowerSeries σ ℂ}
    {a : σ → MvPowerSeries σ ℂ}
    (ha : ∀ i, Adm K (a i)) (hc : ∀ i, constantCoeff (a i) = 0)
    (hf : ∀ i, Adm K (f 0 i))
    (hs : ∀ n i, f (n+1) i = subst a (f n i)) :
    ∃ D : Slack, ∀ n (w : World) i, w.Gauss (fun _ => (D w)⁻¹^(n+1)) (f n i) (D w) := by
  obtain ⟨A,hA⟩ := Adm.uniform ha
  obtain ⟨B,hB⟩ := Adm.uniform hf
  let D := A^2 ⊔ B
  refine ⟨D, fun n w i => ?_⟩
  induction n with
  | zero =>
    have h : B w ≤ D w := le_max_right ..
    simpa using (((hB w i).mono h).restrict (fun _ => inv_anti₀ (B.pos w) h))
  | succ n ih =>
    rw [hs]
    refine ih.subst (fun j => ?_)
      (fun _ => pow_pos (inv_pos.mpr (D.pos w)) _) hc
    rw [inv_pow, inv_pow]
    refine (gauss_smaller (A.one_le w) (one_le_pow₀ (D.one_le w)) (hA w j) (hc j)).restrict
      (fun _ => inv_anti₀ (mul_pos (pow_pos (A.pos w) _) (pow_pos (D.pos w) _)) ?_)
    rw [pow_succ' (D w) (n+1)]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg (D.nonneg w) _)

private lemma adm_revert {f : σ → MvPowerSeries σ ℂ}
    (hu : Unipotent f) (hf : ∀ i, Adm K (f i)) (i) : Adm K (revert f i) where
  mem := PV.Inf.coeff_mem_iff_fixed.mpr fun g hg => by
    rw [hu.map_revert, funext (fun j => PV.Inf.coeff_mem_iff_fixed.mp (hf j).mem g hg)]
  gauss := by
    obtain ⟨A,hA⟩ := Adm.uniform hf
    let D := Slack.arch 8 * A ^ 3
    refine gauss_combine D (Slack.arch 2) fun w => ?_
    have hsmall : (D w)⁻¹ ≤ ((A w)⁻¹)^2 / (w.loss 8 * A w) := by
      have : 0 < w.loss 8 := by cases w <;> norm_num
      have ha := A.pos w
      have h8 := (Slack.arch 8).pos w
      rw [show D w = Slack.arch 8 w * A w ^ 3 by rfl]
      field_simp
      exact Slack.loss_le_arch ..
    have hg := w.gauss_revert hu (inv_pos.mpr (A.pos w))
      ((inv_le_one_of_one_le₀ (A.one_le w)).trans (A.one_le w))
      (hA w) (inv_pos.mpr (D.pos w)) hsmall i
    exact hg.mono (by
      simpa using mul_le_mul (Slack.loss_le_arch w 2)
        (inv_le_one_of_one_le₀ (D.one_le w))
        (inv_pos.mpr (D.pos w)).le ((Slack.arch 2).nonneg w))

theorem admKit : AdmKit where
  C := adm_C
  X := adm_X
  add := adm_add
  mul := adm_mul
  inverse := adm_inverse
  subst hf := adm_subst hf
  revert := adm_revert

end SAV.MX.Path

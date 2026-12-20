module

public import OAI.NumberTheory.RankCircuits.Analytic.Tiling
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Group.Integral

/-! Periodization lemmas toward Poisson summation. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HR.Tiling

open Set MeasureTheory

variable {G E F : Type*} [Countable G]
variable [NormedAddCommGroup E] [MeasureSpace E] [BorelSpace E]
variable [Measure.IsAddRightInvariant (volume : Measure E)]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {e : G → E} {v : ℝ} (T : Tiling e v)

lemma hasSum_integral_add {f : E → F} (hf : Integrable f) :
    HasSum (fun g ↦ ∫ x in T.base, f (x + e g)) (∫ x, f x) := by
  have hu : ⋃ g, T.cell g = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.mpr (T.partitions x).exists
  have h (g) : (∫ x in T.base, f (x + e g)) = ∫ x in T.cell g, f x := by
    simpa [cell, preimage_preimage] using
      (measurePreserving_add_right volume (e g)).setIntegral_preimage_emb
        (Homeomorph.addRight _).measurableEmbedding f (T.cell g)
  simp_rw [h]
  simpa [hu] using hasSum_integral_iUnion T.cell_meas T.cell_disjoint hf.integrableOn

lemma integral_period {f : E → F} (hf : Integrable f) :
    (∫ x in T.base, ∑' g, f (x + e g)) = ∫ x, f x := by
  exact (integral_tsum_of_summable_integral_norm
    (F := fun g x ↦ f (x + e g)) (μ := volume.restrict T.base)
    (fun _ ↦ (hf.comp_add_right _).integrableOn)
    (T.hasSum_integral_add hf.norm).summable).symm.trans (T.hasSum_integral_add hf).tsum_eq

lemma integral_shift_invariant [AddGroup G] (e : G →+ E) (S : Tiling e v)
    {f : E → F} (hf : IntegrableOn f S.base)
    (hp : ∀ x g, f (x + e g) = f x) (y : E) :
    (∫ x in S.base, f (x + y)) = ∫ x in S.base, f x := by
  let h (x : E) := S.base.indicator f (x + y)
  have hi : Integrable h :=
    ((integrable_indicator_iff S.meas).mpr hf).comp_add_right _
  have eqn : (∫ x, h x) = ∫ x in S.base, f x :=
    (integral_add_right_eq_self _ _).trans (integral_indicator S.meas)
  rw [← eqn, ← S.integral_period hi]
  refine setIntegral_congr_fun S.meas fun x _ ↦ ?_
  obtain ⟨g, hg, hu⟩ := S.partitions (x + y)
  rw [tsum_eq_single (-g)]
  · unfold h
    rw [add_right_comm x (e _) y, indicator_of_mem, hp]
    simpa [sub_eq_add_neg] using hg
  · intro a ha
    refine indicator_of_notMem ?_ _
    intro hm
    obtain rfl := hu (-a) (by simpa [add_right_comm] using hm)
    simp at ha

omit [Countable G] [BorelSpace E] [Measure.IsAddRightInvariant (volume : Measure E)] in
lemma vol_real : volume.real T.base = Real.exp v := by
  rw [measureReal_def, T.vol, ENNReal.toReal_ofReal (Real.exp_pos _).le]

omit [Countable G] [BorelSpace E] [Measure.IsAddRightInvariant (volume : Measure E)] in
lemma vol_lt_top : volume T.base < ⊤ := T.vol ▸ ENNReal.ofReal_lt_top

lemma sample {f : E → ℝ} (hf : ∀ x, 0 ≤ f x)
    (a : E → ℝ) (ha : Integrable a)
    (hd : ∀ x y, y ∈ T.base → f x ≤ a (y + x)) :
    ∃ C : ℝ, ∀ x : E, Summable (fun g ↦ f (x + e g)) ∧ ∑' g, f (x + e g) ≤ C := by
  refine ⟨(Real.exp v)⁻¹ * ∫ x, a x, fun x ↦ ?_⟩
  have h := T.hasSum_integral_add (ha.comp_add_right x)
  rw [integral_add_right_eq_self] at h
  have he (g) : f (x + e g) ≤ (Real.exp v)⁻¹ * ∫ y in T.base, a (y + e g + x) := by
    rw [le_inv_mul_iff₀ (Real.exp_pos _), ← T.vol_real]
    rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const T.vol_lt_top.ne)
      (((ha.comp_add_right _).comp_add_right _).integrableOn) T.meas fun y hy ↦ by
        rw [add_right_comm, add_assoc]
        exact hd _ _ hy
  have hs := Summable.of_nonneg_of_le (fun g ↦ hf (x + e g)) he
    (h.summable.mul_left _)
  exact ⟨hs, hasSum_le he hs.hasSum (h.mul_left _)⟩

end OAI.NumberTheory.RankCircuits.HR.Tiling

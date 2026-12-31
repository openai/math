module

public import OAI.NumberTheory.Langlands.HasFreq
import OAI.NumberTheory.Langlands.CountProof
import OAI.NumberTheory.Langlands.FrequencyBound.FrequencyBasic
import OAI.Analysis.Langlands.SchwartzNorm
import OAI.Analysis.Langlands.AngularSchwartzTransform
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Spectral mass on unit intervals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

open MeasureTheory Set Filter EulerData Complex
open scoped ContDiff

variable {F : Type} [Field F] [NumberField F]
    {D : EulerData F} {Z : Measure ℝ} {b : ℝ → ℕ}

private theorem pairing_bound {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ T : ℝ, Z (Icc (T-1) (T+1)) ≤ ENNReal.ofReal C)
    {f : ℝ → ℂ} (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ B : ℝ, ∀ T, ‖∫ t, angFT f (t - T) ∂Z‖ ≤ B := by
  obtain ⟨K,_,h⟩ := integral_bound_neg_rpow (q := 0) (p := 2) le_rfl (by norm_num)
  let g := angFTCLM (hc.toSchwartzMap hd)
  let A := 2 ^ 2 * schwartzBound 2 g
  have hA : 0 ≤ A := mul_nonneg (by norm_num) (apply_nonneg ..)
  refine ⟨A * (K*C), fun T ↦ ?_⟩
  obtain ⟨hi,hb⟩ := h Z T C hC (by simpa)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hA)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _) (.of_forall fun t ↦ ?_)
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    mul_comm, Real.rpow_two]
  change _ * ‖g (t-T)‖ ≤ _
  simpa using one_add_le_schwartzBound (le_refl 2) (Nat.zero_le 2) g (t-T)


namespace EulerData

theorem countWeight_large (hp : 0 < D.shifts.card) (B : ℝ) :
    ∃ T, B < D.countWeight T := by
  obtain ⟨z,hz⟩ := Multiset.card_pos_iff_exists_mem.mp hp
  let c := Real.log D.conductor
  let T := ‖z‖ + Real.exp (B-c)
  refine ⟨T, ?_⟩
  unfold countWeight
  obtain ⟨s,he⟩ := Multiset.exists_cons_of_mem hz
  rw [he, Multiset.map_cons, Multiset.sum_cons, ← add_assoc]
  refine lt_add_of_lt_of_nonneg ?_ (Multiset.sum_nonneg ?_)
  · rw [← sub_lt_iff_lt_add', Real.lt_log_iff_exp_lt (by positivity)]
    have h : T ≤ ‖z + I*T‖ + ‖z‖ :=
      calc
        _ ≤ ‖I * (T : ℂ)‖ := by simpa using le_abs_self T
        _ = ‖z + I*T - z‖ := by rw [add_sub_cancel_left]
        _ ≤ _ := norm_sub_le ..
    change Real.exp (B-c) < _
    linarith [show T = ‖z‖ + Real.exp (B-c) from rfl]
  · intro x hx
    obtain ⟨w,-,rfl⟩ := Multiset.mem_map.mp hx
    exact Real.log_nonneg (by linarith [norm_nonneg (w + I*T)])

/-- The local `O(log)` bound for mass cannot be replaced by bounded mass. -/
theorem HasFreq.mass (h : D.HasFreq Z b) (hp : D.CountParams b)
    (hs : 0 < D.shifts.card) (A : ℝ) :
    ∃ T : ℝ, A < Z.real (Icc T (T+1)) := by
  by_contra! hu
  have := h.bound.growth.isLocallyFiniteMeasure
  have ha := measureReal_nonneg.trans (hu 0)
  have hm T : Z (Icc (T-1) (T+1)) ≤ ENNReal.ofReal (A + A) := by
    have hl := hu (T-1)
    rw [sub_add_cancel] at hl
    have sub : Icc (T-1) (T+1) ⊆ Icc (T-1) T ∪ Icc T (T+1) :=
      fun x hx ↦ (le_total x T).elim (fun he ↦ .inl ⟨hx.1,he⟩) (fun he ↦ .inr ⟨he,hx.2⟩)
    rw [ENNReal.ofReal_add ha ha]
    refine (measure_mono sub).trans ((measure_union_le ..).trans (add_le_add ?_ ?_))
    · rw [← ofReal_measureReal isCompact_Icc.measure_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal hl
    · rw [← ofReal_measureReal isCompact_Icc.measure_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal (hu _)
  obtain ⟨g,hg,hc,hd,_,h0⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (Metric.ball_mem_nhds (0 : ℝ) (show 0 < Real.log 2 by positivity))
  let f (x : ℝ) := (g x : ℂ)
  have fd : ContDiff ℝ ∞ f := ofRealCLM.contDiff.comp hd
  have fc : HasCompactSupport f := hc.comp_left ofReal_zero
  obtain ⟨B,hB⟩ := pairing_bound (add_nonneg ha ha) hm fd fc
  obtain ⟨C,_,hC⟩ := modulate_error fd fc (by
    intro x hx
    have hgx : x ∈ Function.support g := by simpa [f] using hx
    simpa using hg (subset_tsupport g hgx))
  obtain ⟨T,hT⟩ := countWeight_large hs (C * D.shifts.card + B)
  have e := hC hp T
  rw [h.trace _ (modulate_contDiff fd _) (modulate_compact fc _),
    sub_sub_cancel, show f 0 = 1 by simp [f,h0], mul_one, norm_sub_rev] at e
  simp only [modulate_angFT] at e
  apply hT.not_ge
  refine (show D.countWeight T ≤ ‖(D.countWeight T : ℂ)‖ by simpa using le_abs_self _).trans ?_
  exact (norm_le_norm_sub_add _ _).trans (add_le_add e (hB T))

theorem HasFreq.mass_atoms (h : D.HasFreq Z b) (hp : D.CountParams b)
    (hs : 0 < D.shifts.card) (A : ℝ) :
    ∃ (T : ℝ) (s : Finset ℝ), ↑s ⊆ Icc T (T+1) ∧ A < ∑ t ∈ s, Z.real {t} := by
  obtain ⟨T,hT⟩ := h.mass hp hs A
  have := h.bound.growth.isLocallyFiniteMeasure
  have hf := h.bound.finite_inter_support (show IsCompact (Icc T (T+1)) from isCompact_Icc)
  refine ⟨T,hf.toFinset, ?_, ?_⟩
  · rw [hf.coe_toFinset]
    exact inter_subset_left
  rw [sum_measureReal_singleton, hf.coe_toFinset]
  refine hT.trans_eq (measureReal_congr ?_)
  filter_upwards [Measure.support_mem_ae (μ := Z)] with x hx
  exact propext ⟨fun h ↦ ⟨h,hx⟩, fun h ↦ h.1⟩

theorem HasFreq.infinite_atoms (h : D.HasFreq Z b) (hp : D.CountParams b)
    (hs : 0 < D.shifts.card) : Set.Infinite {t | 0 < Z.real {t}} := by
  intro hf
  obtain ⟨_,s,_,h⟩ := h.mass_atoms hp hs (∑ t ∈ hf.toFinset, Z.real {t})
  apply h.not_ge
  calc
    _ ≤ ∑ t ∈ s ∪ hf.toFinset, Z.real {t} :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun _ _ _ ↦ measureReal_nonneg)
    _ = _ := (Finset.sum_subset Finset.subset_union_right (fun t _ ht ↦
      le_antisymm (le_of_not_gt (fun h ↦ ht (hf.mem_toFinset.mpr h))) measureReal_nonneg)).symm

end EulerData

end OAI.NumberTheory.Langlands

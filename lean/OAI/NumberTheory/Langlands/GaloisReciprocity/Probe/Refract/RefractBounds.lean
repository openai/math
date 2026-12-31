module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Refract
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Resonance
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ResonanceShift

/-!
# Local conductor bounds and ordinary cancellation
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Refract

open MeasureTheory.Langlands

open WeilDegree UpperRam _root_.MeasureTheory Set

variable {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
variable {θ : W × SU2 → ℝ}

lemma cosine_kernel {w : W} (hw : w ∈ inertia W) {z : ℝ}
    (h : Cosine θ (w, 1) z) : Cosine (kernel θ) w z := by
  intro v
  simp only [kernel, WeilDegree.time_eq, deg_mul, deg_inv, show deg w = 0 from hw,
    neg_zero, zero_add, ← map_add, ← map_smul]
  congr 1
  funext x
  simpa using h (v,x)

variable [MeasurableSpace W] [BorelSpace W] [UpperRam W]

lemma Visible.defect_nonneg (h : Visible θ) (r) : 0 ≤ defect θ r := by
  rw [defect, sub_nonneg]
  apply le_trans (b := ∫ _u : ram (W := W) r, θ 1 ∂haarProb _)
  · have hc : Continuous (fun u : ram (W := W) r => θ (u.val, 1)) :=
      h.continuous.comp (continuous_subtype_val.prodMk continuous_const)
    exact integral_mono
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const _) fun u => h.bound ⟨_, ram_le _ _ u.prop⟩
  · simp

lemma Visible.cond_nonneg (h : Visible θ) : 0 ≤ cond θ :=
  add_nonneg (sub_nonneg.mpr h.beta_le) (integral_nonneg h.defect_nonneg)

lemma Visible.cosine (h : Visible θ) {t : ℝ} (ht : 0 ≤ t)
    {w : W} (hw : w ∈ ram t) {z : ℝ} (hz : z ≠ 2) (he : Cosine θ (w, 1) z) :
    θ 1 * (t+1) ≤ cond θ ∧ ∀ j, beta θ j = 0 := by
  have hwi := ram_le _ _ hw
  have hb (j) : beta θ j = 0 := by
    refine Cosine.mean_zero (h := ⟨w, hwi⟩) ?_
      (h.continuous_kernel.comp (continuous_scan j)) hz
    intro u
    simpa [scan, mul_assoc] using cosine_kernel hwi he (scan j u)
  refine ⟨?_, hb⟩
  rw [cond, hb, sub_zero, mul_add, mul_one, add_comm, add_le_add_iff_left]
  apply le_trans _ (setIntegral_mono_set h.integrable
    (.of_forall h.defect_nonneg) (Ioc_subset_Ioi_self (b := 0) (a := t)).eventuallyLE)
  apply le_trans (b := ∫ _ in Ioc 0 t, θ 1)
  · simp [ht, mul_comm]
  refine le_of_eq (setIntegral_congr_fun measurableSet_Ioc (fun r hr => ?_))
  rw [defect]
  refine (sub_eq_self.mpr ?_).symm
  have hwr := UpperRam.antitone hr.2 hw
  refine Cosine.mean_zero (h := ⟨w, hwr⟩) ?_
    (h.continuous.comp (continuous_subtype_val.prodMk continuous_const)) hz
  intro u
  simpa using he (u.val,1)

lemma measure_subgroup {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (U : Subgroup G) (h : IsOpen (U : Set G)) :
    (haarProb G).real U = (U.index : ℝ)⁻¹ := by
  have : U.FiniteIndex := by
    let V : OpenSubgroup G := ⟨U, h⟩
    constructor
    change Nat.card (G ⧸ V.toSubgroup) ≠ 0
    generalize V = V'
    exact Nat.card_pos.ne'
  apply eq_inv_of_mul_eq_one_right
  simpa [measureReal_def] using congrArg ENNReal.toReal
    (MeasureTheory.Subgroup.index_mul_measure U h.measurableSet (haarProb G))

omit [UpperRam W] in
private lemma avg_le (J U : Subgroup W) [CompactSpace U]
    (hj : IsOpen (J.subgroupOf U : Set U)) {f : U → ℝ} (hc : Continuous f)
    {a : ℝ} (hf : ∀ g, f g ≤ a) (herase : ∀ g : U, g.val ∉ J → f g = 0) :
    (∫ g, f g ∂haarProb U) ≤ (J.relIndex U : ℝ)⁻¹ * a := by
  refine (integral_mono
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((integrable_const a).indicator hj.measurableSet) ?_).trans ?_
  · intro g
    by_cases h : g ∈ (J.subgroupOf U : Set U)
    · rw [indicator_of_mem h]; exact hf g
    · rw [indicator_of_notMem h, herase g h]
  · rw [integral_indicator hj.measurableSet, setIntegral_const, measure_subgroup _ hj]
    exact le_rfl

variable (J : Subgroup W) (hj : IsOpen (J.subgroupOf (inertia W) : Set (inertia W)))
    (he : ∀ u : inertia W, u.val ∉ J → θ (u.val, 1) = 0)
include hj he

lemma Visible.le_defect (h : Visible θ) (r) :
    θ 1 * (1 - (J.relIndex (ram r) : ℝ)⁻¹) ≤ defect θ r := by
  have hj' := hj.preimage (show Continuous
    (fun u : ram r => (⟨u.val, ram_le _ _ u.prop⟩ : inertia W)) from
    continuous_subtype_val.subtype_mk _)
  rw [defect, mul_sub, mul_one, sub_le_sub_iff_left, mul_comm]
  exact avg_le J (ram r) hj'
    (h.continuous.comp (continuous_subtype_val.prodMk continuous_const))
    (fun u => h.bound ⟨_, ram_le _ _ u.prop⟩)
    (fun u => he ⟨_, ram_le _ _ u.prop⟩)

lemma Visible.beta_zero_le (h : Visible θ) {b : ℝ} (hb : 0 ≤ b)
    (hk : ∀ u : inertia W, kernel θ u = b * θ (u.val, 1)) :
    beta θ 0 ≤ b * ((J.relIndex (inertia W) : ℝ)⁻¹ * θ 1) := by
  simp_rw [beta, scan, pow_zero, mul_one, hk, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (avg_le J _ hj
    (h.continuous.comp (continuous_subtype_val.prodMk continuous_const)) h.bound he) hb

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Refract

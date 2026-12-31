module

public import OAI.NumberTheory.Langlands.Score.WidthSubmod
public import OAI.NumberTheory.Langlands.GaussianRows.Compare
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Expected width against Gaussian charges

Not to be confused with mean width of a convex body in Euclidean space.
Here we test a score on an array with charges sampled from a centered
Gaussian process.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory ProbabilityTheory

namespace GaussianRows

variable {I : Type}

theorem integral_sq (Z : GaussianRows I) (i : I) :
    ∫ g, Z.draw g i ^ 2 ∂std Z.Col = Z.var i := by
  rw [← integral_map (φ := fun g => Z.draw g i) (f := fun x => x ^ 2)
      (Continuous.aemeasurable ((continuous_apply i).comp Z.continuous_draw)) (by fun_prop), map_draw_eval]
  have h := variance_id_gaussianReal (μ := 0) (v := (Z.var i).toNNReal)
  rw [variance_eq_integral aemeasurable_id] at h
  simpa [Real.coe_toNNReal _ (var_nonneg _ _)] using h

def absMean : ℝ := ∫ t, |t| ∂gaussianReal 0 1

theorem absMean_pos : 0 < absMean := by
  by_contra! h
  have hzero : (fun t => |t|) =ᵐ[gaussianReal 0 1] 0 := by
    apply (integral_eq_zero_iff_of_nonneg (fun t => abs_nonneg t) _).mp
    · exact h.antisymm (integral_nonneg (fun _ => abs_nonneg _))
    · exact ((memLp_id_gaussianReal 1).integrable (by simp)).abs
  have hs : ∫ t, t^2 ∂gaussianReal 0 1 = 0 := by
    refine (integral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
    filter_upwards [hzero] with t ht
    simp [abs_eq_zero.mp ht]
  have hv := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral aemeasurable_id] at hv
  simp [hs] at hv

end GaussianRows

namespace Score

open GaussianRows

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C]
  {I : Type} [Fintype I]

section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {x : Ω → I → ℝ} (X : I → C)

theorem memLp_chargeRms (hx : ∀ i, MemLp (x · i) 2 μ) :
    MemLp (fun ω => chargeRms X (x ω)) 2 μ := by
  have hsq : Integrable (fun ω => chargeRms X (x ω)^2) μ := by
    simp_rw [chargeRms_sq]
    exact (integrable_finsetSum _ fun i _ =>
      (hx i).integrable_sq.const_mul _).div_const _
  refine (memLp_two_iff_integrable_sq ?_).mpr hsq
  refine (Real.continuous_sqrt.comp_aestronglyMeasurable hsq.aestronglyMeasurable).congr ?_
  exact Filter.Eventually.of_forall fun _ => Real.sqrt_sq (chargeRms_nonneg ..)

theorem integral_chargeRms_le [IsProbabilityMeasure μ]
    (hx : ∀ i, MemLp (x · i) 2 μ) {r : ℝ} (hr : 0 ≤ r)
    (hm : ∀ i, ∫ ω, x ω i ^ 2 ∂μ ≤ r ^ 2) :
    ∫ ω, chargeRms X (x ω) ∂μ ≤ r := by
  have hv := variance_nonneg (fun ω => chargeRms X (x ω)) μ
  rw [variance_eq_sub (memLp_chargeRms X hx), sub_nonneg] at hv
  apply le_of_sq_le_sq _ hr
  refine hv.trans ?_
  simp only [Pi.pow_apply, chargeRms_sq]
  rw [integral_div, integral_finsetSum _ (fun i _ => (hx i).integrable_sq.const_mul _)]
  rcases ((len C).nonneg (bipro X)).eq_or_lt with h|h
  · rw [← h, div_zero]; exact sq_nonneg _
  rw [div_le_iff₀ h, Length.apply_bipro, mul_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hm i) ((len C).nonneg _)

end

variable {X : I → C} {F G : Score (Sb (bipro X))}

theorem isGauge_width (hf : F.L2) : IsGauge F.width where
  lip := ⟨_, lipschitzWith_width hf⟩
  shift := width_add_const hf
  submod := width_submod hf
  scale x _ hc := by rw [width_smul, abs_of_nonneg hc]

theorem integrable_width (hf : F.L2) (Z : GaussianRows I) :
    Integrable (fun g => F.width (Z.draw g)) (std Z.Col) :=
  (isGauge_width hf).integrable Z.integrable_draw

def gwidth (F : Score (Sb (bipro X))) (Z : GaussianRows I) : ℝ :=
  ∫ g, F.width (Z.draw g) ∂std Z.Col

theorem gwidth_nonneg (hf : F.L2) (Z : GaussianRows I) : 0 ≤ F.gwidth Z :=
  integral_nonneg fun _ => width_nonneg hf _

theorem gwidth_eq_val (F : Score (Sb (bipro X))) (Z : GaussianRows I) :
    F.gwidth Z = val F.width Z 0 := by simp [gwidth, val]

theorem gwidth_mono (hf : F.L2) {Z Y : GaussianRows I}
    (h : ∀ i j, Z.inc i j ≤ Y.inc i j) : F.gwidth Z ≤ F.gwidth Y := by
  rw [gwidth_eq_val, gwidth_eq_val]
  exact GaussianRows.compare (isGauge_width hf) h

theorem gwidth_congr (hf : F.L2) {Z Y : GaussianRows I}
    (h : ∀ i j, Z.inc i j = Y.inc i j) : F.gwidth Z = F.gwidth Y :=
  le_antisymm (gwidth_mono hf fun i j => (h i j).le) (gwidth_mono hf fun i j => (h i j).ge)

theorem gwidth_oneCol (hf : F.L2) (x : I → ℝ) :
    F.gwidth (oneCol x) = absMean * F.width x := by
  rw [gwidth_eq_val, (isGauge_width hf).val_oneCol]
  simp [width_smul, integral_mul_const, absMean]

theorem gwidth_scale (F : Score (Sb (bipro X))) (Z : GaussianRows I) (c : ℝ) :
    F.gwidth (Z.scale c) = |c| * F.gwidth Z := by
  simp [gwidth, draw_scale, width_smul, integral_const_mul]

theorem scale_gwidth (F : Score (Sb (bipro X))) (Z : GaussianRows I)
    {c : ℝ} (hc : 0 ≤ c) :
    (F.scale c).gwidth Z = c * F.gwidth Z := by
  simp [gwidth, scale_width _ _ hc, integral_const_mul]

theorem gwidth_cat_le (hf : F.L2) (Z Y : GaussianRows I) :
    F.gwidth (Z.cat Y) ≤ F.gwidth Z + F.gwidth Y := by
  have h := isGauge_width hf
  rw [gwidth_eq_val, h.val_cat]
  calc
    _ ≤ ∫ g, F.width (Z.draw g) + F.gwidth Y ∂std Z.Col := by
      refine integral_mono (h.integrable_cat Z Y 0).integral_prod_left
        ((integrable_width hf Z).add (integrable_const _)) ?_
      intro g
      change val F.width Y (0 + Z.draw g) ≤ F.width (Z.draw g) + _
      rw [zero_add, val]
      exact (integral_mono (h.integrable_draw_add ..)
        ((integrable_const _).add (integrable_width hf Y))
        (fun _ => width_add_le hf _ _)).trans (le_of_eq (by
          simp only [Pi.add_apply]
          rw [integral_add (integrable_const _) (integrable_width hf Y)]
          simp [gwidth]))
    _ = _ := by rw [integral_add (integrable_width hf Z) (integrable_const _)]; simp [gwidth]

theorem gwidth_le_sum (hf : F.L2) {A : Type*} [Fintype A] (Z : GaussianRows I)
    (Y : A → GaussianRows I) (h : ∀ i j, Z.inc i j ≤ ∑ a, (Y a).inc i j) :
    F.gwidth Z ≤ ∑ a, F.gwidth (Y a) := by
  have aux (s : Finset A) : ∃ W : GaussianRows I,
      (∀ i j, W.inc i j = ∑ a ∈ s, (Y a).inc i j) ∧ F.gwidth W ≤ ∑ a ∈ s, F.gwidth (Y a) := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨oneCol 0, by simp, by simp [gwidth_oneCol hf]⟩
    | @insert a s ha ih =>
      obtain ⟨W,hW,hW'⟩ := ih
      exact ⟨(Y a).cat W, by simp [hW, ha], by
        rw [Finset.sum_insert ha]
        exact (gwidth_cat_le hf _ _).trans (by gcongr)⟩
  obtain ⟨W,hW,hW'⟩ := aux Finset.univ
  exact (gwidth_mono hf (fun i j => (h i j).trans_eq (hW i j).symm)).trans hW'

theorem abs_sub_gwidth (hf : F.L2) (hg : G.L2) (Z : GaussianRows I)
    {r : ℝ} (hr : 0 ≤ r) (hv : ∀ i, Z.var i ≤ r^2) :
    |F.gwidth Z - G.gwidth Z| ≤ 2 * r * F.nd2 G := by
  have hx (i) : MemLp (Z.draw · i) 2 (std Z.Col) := by simpa using Z.memLp_eval i 2
  rw [gwidth, gwidth, ← integral_sub (integrable_width hf Z) (integrable_width hg Z)]
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ g, 2 * chargeRms X (Z.draw g) * F.nd2 G ∂std Z.Col := integral_mono
      ((integrable_width hf Z).sub (integrable_width hg Z)).abs
      ((((memLp_chargeRms X hx).integrable (by norm_num)).const_mul _).mul_const _)
      (fun _ => abs_width_sub_le hf hg _)
    _ ≤ _ := by
      rw [integral_mul_const, integral_const_mul]
      have : 0 ≤ F.nd2 G := by unfold nd2 d2; positivity
      gcongr
      exact integral_chargeRms_le X hx hr (by simpa [integral_sq] using hv)

end OAI.NumberTheory.Langlands.Score

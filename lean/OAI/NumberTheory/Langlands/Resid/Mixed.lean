module

public import OAI.Geometry.Langlands.GaussianStates.Gaussian
public import OAI.NumberTheory.Langlands.Resid.Converge
import OAI.Geometry.Langlands.Zoom.Growth
import OAI.NumberTheory.Langlands.Normal.Gaussian
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.Probability.Langlands.Call

/-! Gaussianity of linear combinations with opposite coefficient signs. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.Resid

open Geometry.Langlands Probability.Langlands

open _root_.MeasureTheory Filter Set Topology ProbabilityTheory

private def γ (σ : ℝ) := gaussianReal 0 (σ ^ 2).toNNReal

private theorem γ_integrable (σ : ℝ) : Integrable id (γ σ) :=
  (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl

private theorem γ_map (a σ : ℝ) : (γ σ).map (a * ·) = γ (a*σ) := by
  simp only [γ, Normal.gaussian_sq]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simp_rw [Function.comp_def, mul_assoc]

private theorem continuous_std (s : ℝ) : Continuous (fun σ => callPayoff (γ σ) s) := by
  let μ := gaussianReal 0 1
  have hμ : Integrable id μ := (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  let C := ∫ x, |x| ∂μ
  have hp (σ : ℝ) : callPayoff (γ σ) s = ∫ x, max (σ*x - s) 0 ∂μ := by
    rw [γ, Normal.gaussian_sq, callPayoff_map (by fun_prop)]
  have hi (σ : ℝ) : Integrable (fun x => max (σ*x - s) 0) μ :=
    ((hμ.const_mul σ).sub (integrable_const _)).sup (integrable_const _)
  have bound (σ τ : ℝ) : callPayoff (γ σ) s - callPayoff (γ τ) s ≤ C * |σ-τ| := by
    rw [hp, hp, ← integral_sub (hi σ) (hi τ), mul_comm C]
    unfold C
    rw [← integral_const_mul]
    refine integral_mono ((hi σ).sub (hi τ)) (hμ.abs.const_mul _) (fun x => ?_)
    change max (σ*x - s) 0 - max (τ*x - s) 0 ≤ |σ-τ| * |x|
    rw [← abs_mul, sub_mul, sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left (τ*x - s) 0, le_abs_self (σ*x - τ*x)])
      (add_nonneg (abs_nonneg _) (le_max_right ..))
  apply LipschitzWith.continuous (K := ⟨C, integral_nonneg fun _ => abs_nonneg _⟩)
  apply LipschitzWith.of_dist_le_mul
  intro σ τ
  rw [Real.dist_eq, Real.dist_eq, abs_sub_le_iff]
  exact ⟨bound σ τ, (bound τ σ).trans_eq (by rw [abs_sub_comm]; rfl)⟩

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [MetricSpace X] [BTMetric X] [BT.Flat X]
variable {o : X} {R : Type*} [CompleteLattice R] [Ranked R] [CutOK R] (D : Resid o R)
variable {S : Set X} (h : GaussianStates S) (ho : o ∈ S) {x y : X} (hx : x ∈ S) (hy : y ∈ S)
include h ho hx hy

private theorem call_limit (s : ℝ) :
    gap (D.log x) (shift (D.log y) s) = callPayoff (γ ((D.log x).d2 (D.log y))) s := by
  rw [← D.log_shift]
  refine tendsto_nhds_unique (D.tendsto_gap _ _)
    (((continuous_std s).continuousAt.tendsto.comp (D.tendsto_d2 x y)).congr' ?_)
  have e : Ioc (0:ℝ) 1 ∈ 𝓝[>] (0:ℝ) := Ioc_mem_nhdsGT zero_lt_one
  filter_upwards [e] with t ht
  rw [Zoom.interp_shift_right _ _ _ ht.1.le ht.2, ← callPayoff_displacement,
    h.gaussian (h.convex ho hy ht.1.le ht.2) (h.convex ho hx ht.1.le ht.2),
    Function.comp_apply, dist_comm (interp o y t)]
  generalize dist (interp o x t) (interp o y t) = d
  change callPayoff (γ (d/t)) s = callPayoff (γ d) (t*s) / t
  rw [eq_div_iff ht.1.ne', mul_comm, ← callPayoff_map_mul _ ht.1.le, γ_map,
    mul_div_cancel₀ _ ht.1.ne']

private theorem diff_realized {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω]
    {G : Grid Ω R} {f g : Ω → ℝ}
    (hf : G.Realizes (D.log x).toScore f) (hg : G.Realizes (D.log y).toScore g) :
    G.law.map (fun w => f w - g w) = γ ((D.log x).d2 (D.log y)) := by
  let : IsFiniteMeasure (γ ((D.log x).d2 (D.log y))) := by unfold γ; infer_instance
  refine measure_ext_of_callPayoff ?_ (γ_integrable _) fun s =>
    (LogFormulas.call _ _ hf hg s).trans (D.call_limit h ho hx hy s)
  exact (integrable_id_map (hf.meas.sub hg.meas).aemeasurable).mpr
    ((hf.integrable (D.log x).l2.l1).sub (hg.integrable (D.log y).l2.l1))

public theorem mixed (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ v, ((D.log x).pairLaw (D.log y)).map (fun z => a * z.1 - b * z.2) = gaussianReal 0 v := by
  let c := a + b + 1
  have hc : 0 < c := by unfold c; linarith
  have ha₁ : 0 ≤ a/c := div_nonneg ha hc.le
  have ha₂ : a/c ≤ 1 := (div_le_one hc).mpr (by unfold c; linarith)
  have hb₁ : 0 ≤ b/c := div_nonneg hb hc.le
  have hb₂ : b/c ≤ 1 := (div_le_one hc).mpr (by unfold c; linarith)
  rw [← Score.law_pairGrid]
  let G := (D.log x).pairGrid (D.log y)
  have hf : G.Realizes (D.log (interp o x (a/c))).toScore (fun z => a/c * z.1) := by
    rw [D.log_interp _ ha₁ ha₂]
    exact ((D.log x).realizes_fst _).scale ha₁
  have hg : G.Realizes (D.log (interp o y (b/c))).toScore (fun z => b/c * z.2) := by
    rw [D.log_interp _ hb₁ hb₂]
    exact ((D.log x).realizes_snd _).scale hb₁
  have e : (fun z : ℝ × ℝ => a * z.1 - b * z.2) =
      (c * ·) ∘ (fun z => a/c * z.1 - b/c * z.2) := by
    funext z
    rw [Function.comp_apply]
    field_simp
  change ∃ _, G.law.map _ = _
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop),
    D.diff_realized h ho (h.convex ho hx ha₁ ha₂) (h.convex ho hy hb₁ hb₂) hf hg, γ_map]
  exact ⟨_,rfl⟩

end OAI.NumberTheory.Langlands.Resid

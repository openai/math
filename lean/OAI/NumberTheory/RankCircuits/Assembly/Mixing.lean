module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import OAI.NumberTheory.RankCircuits.Window.Integral
public import OAI.NumberTheory.RankCircuits.Cash

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open scoped Topology


open MeasureTheory Window CompactlySupported

/-- A positive functional on bounded functions, linearly extended to all functions.
Not required to have mass one here. -/
structure Span (I : Type*) where
  eval : (I → ℝ) →ₗ[ℝ] ℝ
  pos (f) (C : ℝ) : (∀ i, 0 ≤ f i ∧ f i ≤ C) → 0 ≤ eval f

namespace Span

variable {I : Type*} (M : Span I)

def mass := M.eval (fun _ => 1)

lemma le (f g : I → ℝ) {C : ℝ} (h : ∀ i, f i ≤ g i ∧ g i - f i ≤ C) : M.eval f ≤ M.eval g := by
  have a := M.pos (g-f) C (fun i => ⟨sub_nonneg.mpr (h i).1, (h i).2⟩)
  rwa [map_sub,sub_nonneg] at a

lemma const (c : ℝ) : M.eval (fun _ => c) = c * M.mass := by
  rw [mass, ← smul_eq_mul, ← map_smul]
  congr 1
  ext
  simp

lemma bound {f : I → ℝ} {c : ℝ} (h : ∀ i, |f i| ≤ c) :
    |M.eval f| ≤ c * M.mass := by
  apply abs_le.mpr
  rw [← neg_mul,← M.const,← M.const]
  constructor
  · exact M.le _ _ (C:=2*c) fun i => by have := abs_le.mp (h i); constructor <;> linarith
  · exact M.le _ _ (C:=2*c) fun i => by have := abs_le.mp (h i); constructor <;> linarith

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E]
variable (μ : I → Measure E) [∀ i, IsProbabilityMeasure (μ i)]

private def func : C_c(E, ℝ) →ₚ[ℝ] ℝ where
  toFun f := M.eval fun i => ∫ z, f z ∂μ i
  map_add' f g := by
    rw [← map_add]
    congr 1; ext i
    exact integral_add f.integrable g.integrable
  map_smul' c f := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1; ext i
    exact integral_const_mul c f
  monotone' := by
    intro f g h
    refine M.le _ _ (C:=‖(g-f).toBoundedContinuousFunction‖) fun i =>
      ⟨integral_mono f.integrable g.integrable h, ?_⟩
    rw [← integral_sub g.integrable f.integrable]
    apply le_of_abs_le
    exact abs_int_le (fun z => by simpa using (g-f).toBoundedContinuousFunction.norm_coe_le_norm z)

private def mix := RealRMK.rieszMeasure (M.func μ)

private theorem finiteMix : IsFiniteMeasure (M.mix μ) := by
  constructor
  unfold mix
  rw [isOpen_univ.measure_eq_iSup_isCompact]
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r:=M.mass))
  refine iSup_le fun K => iSup_le fun _ => iSup_le fun hk => ?_
  obtain ⟨f,hf,-,hc,h⟩ := exists_continuous_one_zero_of_isCompact hk isClosed_empty (by simp)
  apply (RealRMK.rieszMeasure_le_of_eq_one _ (f:=⟨f,hc⟩) (fun z => (h z).1) hk hf).trans
  apply ENNReal.ofReal_le_ofReal
  rw [← one_mul M.mass]
  apply le_of_abs_le
  exact M.bound (fun _ => abs_int_le (fun z => by
    simpa [abs_of_nonneg (h z).1] using (h z).2))

/-- A uniformly first-moment bounded family of probabilities has a
representing mixture against M (no external measurability needed). -/
theorem mixture {K : ℝ} (hi : ∀ i, Integrable (‖·‖) (μ i))
    (hk : ∀ i, ∫ z, ‖z‖ ∂μ i ≤ K) :
    ∃ ν : Measure E, IsFiniteMeasure ν ∧
      ∀ (f : E → ℝ), Continuous f → ∀ {C : ℝ}, (∀ z, |f z| ≤ C) →
        ∫ z, f z ∂ν = M.eval (fun i => ∫ z, f z ∂μ i) := by
  let := M.finiteMix μ
  refine ⟨M.mix μ, inferInstance, ?_⟩
  intro f hf C hc
  have hC : 0 ≤ C := (abs_nonneg _).trans (hc 0)
  let g (n : ℕ) : C_c(E, ℝ) :=
    ⟨⟨fun z => f z * max 0 (1 - ‖z‖/(n+1)), by fun_prop⟩, by
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (n+1:ℝ))
      intro z (hz : f z * max 0 (1 - ‖z‖/(n+1)) ≠ 0)
      rw [Metric.mem_closedBall,dist_zero_right]
      by_contra! h
      rw [max_eq_left (by cash [Nat.cast_nonneg (α:=ℝ) n]),mul_zero] at hz
      contradiction⟩
  have zero (c : ℝ) : Tendsto (fun n : ℕ => c/(n+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have ht : Tendsto (fun n => ∫ z, g n z ∂M.mix μ) atTop (𝓝 (∫ z, f z ∂M.mix μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun _ => (g _).continuous.aestronglyMeasurable) (integrable_const _) ?_ ?_
    · refine fun n => Eventually.of_forall fun z => ?_
      change ‖f z * max 0 (1 - ‖z‖/(n+1))‖ ≤ _
      rw [norm_eq_abs]
      cash [hc z, norm_nonneg z]
    · refine Eventually.of_forall fun z => ?_
      simpa using! ((tendsto_const_nhds (x:=(0:ℝ))).max
        ((zero ‖z‖).const_sub 1)).const_mul (f z)
  have ha := (ht.sub_const (M.eval (fun i => ∫ z, f z ∂μ i))).abs
  have b := ((zero C).mul_const K).mul_const M.mass
  rw [zero_mul,zero_mul] at b
  suffices h : (|(∫ z, f z ∂M.mix μ) - M.eval (fun i => ∫ z, f z ∂μ i)|) ≤ 0 by
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
  refine le_of_tendsto_of_tendsto' ha b fun n => ?_
  rw [mix,RealRMK.integral_rieszMeasure]
  change |M.eval _ - M.eval _| ≤ _
  rw [← map_sub]
  refine M.bound fun i => ?_
  rw [Pi.sub_apply, ← integral_sub (g n).integrable (intable_c hf.aestronglyMeasurable C hc)]
  apply abs_int_bound (fun z => C/(n+1)*‖z‖) ((hi i).const_mul _)
  · intro z
    change |f z * max 0 (1 - ‖z‖/(n+1)) - f z| ≤ _
    cash [hc z,norm_nonneg z]
  · rw [integral_const_mul]; gcongr; exact hk i

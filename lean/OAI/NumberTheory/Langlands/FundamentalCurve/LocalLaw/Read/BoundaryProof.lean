module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Read.Boundary
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Read.BoundaryMass
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.RadialOps

/-!
# Boundary conclusion (including Hausdorff corollary)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Read

open MeasureTheory.Langlands

open Set Filter Topology _root_.MeasureTheory
open scoped ENNReal

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {G : Type} [Group G] [TopologicalSpace G]
variable (F : RealField D G) (c : ℝ → G)
variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private lemma small {X : Type} [MeasurableSpace X] (μ : Measure X) (p : X → ℝ)
    (mp : Measurable p) {n : ℕ} (hn : 0 < n)
    (fin : (∫⁻ y, ((ENNReal.ofReal (p y))^n)⁻¹ ∂μ) ≠ ∞)
    {e : ℝ≥0∞} (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ≤ δ, μ {y | p y ≤ r} ≤ e * (ENNReal.ofReal r)^n := by
  let B (r : ℝ) := {y | p y ≤ r}
  have m (r) : MeasurableSet (B r) := measurableSet_le mp measurable_const
  let f (y : X) := ((ENNReal.ofReal (p y))^n)⁻¹
  have mf : Measurable f := by unfold f; fun_prop
  have pos : ∀ᵐ y ∂μ, 0 < p y := by
    filter_upwards [ae_lt_top mf fin] with y hy
    by_contra! non
    simp [f, non, hn.ne', ENNReal.ofReal_of_nonpos] at hy
  have t : Tendsto (fun r => ∫⁻ y, (B r).indicator f y ∂μ) (𝓝 0) (𝓝 0) := by
    rw [show (0:ℝ≥0∞) = ∫⁻ _y : X, (0:ℝ≥0∞) ∂μ by simp]
    refine tendsto_lintegral_filter_of_dominated_convergence f
      (.of_forall fun r => mf.indicator (m r))
      (.of_forall fun _ => .of_forall fun _ => indicator_le_self _ _ _) fin ?_
    filter_upwards [pos] with y hy
    exact tendsto_const_nhds.congr' ((gt_mem_nhds hy).mono fun r hr =>
      (indicator_of_notMem (by exact not_le.mpr hr : y ∉ B r) _).symm)
  obtain ⟨δ,hδ,lo⟩ := ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and
    ((t.eventually (gt_mem_nhds he)).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨δ,hδ,fun r hr => ?_⟩
  rw [mul_comm e]
  apply le_trans _ (mul_le_mul' le_rfl lo.le)
  calc
    μ (B r) = ∫⁻ y, (B r).indicator (fun _ => 1) y ∂μ := by simp [lintegral_indicator (m r)]
    _ ≤ ∫⁻ y, (ENNReal.ofReal r)^n * (B δ).indicator f y ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [pos] with y hy
      by_cases mem : y ∈ B r
      · change p y ≤ r at mem
        rw [indicator_of_mem (show y ∈ B r from mem),
          indicator_of_mem (show y ∈ B δ from mem.trans hr)]
        have one : (ENNReal.ofReal (p y))^n * f y = 1 :=
          ENNReal.mul_inv_cancel (by positivity) (by finiteness)
        simpa only [one] using show (ENNReal.ofReal (p y))^n * f y ≤ _ by gcongr
      · exact (indicator_of_notMem mem _).trans_le bot_le
    _ = _ := lintegral_const_mul' _ _ (by finiteness)

private lemma thin (h : Both (tie F 1) 1) : Thin F := by
  let μ := haarProb G
  have balls {e : ℝ≥0∞} (he : 0 < e) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ r ≤ δ, ∀ x, μ {y | F.cost x y 1 ≤ r} ≤ e * (ENNReal.ofReal r)^F.n := by
    have int : (∫⁻ y, ((ENNReal.ofReal (F.cost 1 y 1))^F.n)⁻¹ ∂μ) = 1 := h.1 1
    obtain ⟨δ,hδ,b⟩ := small μ (fun y => F.cost 1 y 1)
      ((F.continuous.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))).measurable)
      F.pos (by rw [int]; simp) he
    refine ⟨δ,hδ,fun r hr x => ?_⟩
    have pre : (x * ·) ⁻¹' {y | F.cost x y 1 ≤ r} = {y | F.cost 1 y 1 ≤ r} := by
      ext y
      change F.cost x (x*y) 1 ≤ r ↔ F.cost 1 y 1 ≤ r
      rw [← F.gauge x 1 y, mul_one]
    simpa only [← pre, measure_preimage_mul] using b r hr
  constructor
  · intro ε hε
    obtain ⟨δ,hδ,b⟩ := balls (ENNReal.ofReal_pos.mpr hε)
    exact ⟨δ,hδ,fun r hr => b r hr.2⟩
  intro A
  by_cases a : 0 < A
  swap
  · exact ⟨1,zero_lt_one,fun _ _ _ _ _ => (ENNReal.ofReal_of_nonpos (not_lt.mp a)).trans_le bot_le⟩
  let E := ENNReal.ofReal A
  have inv : E * E⁻¹ = 1 := ENNReal.mul_inv_cancel (by unfold E; positivity) ENNReal.ofReal_ne_top
  obtain ⟨δ,hδ,b⟩ := balls (e := E⁻¹) (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top)
  refine ⟨δ,hδ,fun S r cov size diam => ?_⟩
  calc
    E = E * μ (⋃ i, S i) := by rw [cov, measure_univ, mul_one]
    _ ≤ E * ∑' i, μ (S i) := mul_le_mul' le_rfl (measure_iUnion_le S)
    _ ≤ ∑' i, (ENNReal.ofReal (r i))^F.n := by
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum (fun i => ?_)
      rcases (S i).eq_empty_or_nonempty with empty | ⟨x,hx⟩
      · simp [empty]
      have le := le_trans (measure_mono (fun y hy => diam i x hx y hy)) (b _ (size i).2 x)
      apply (mul_le_mul' (le_refl E) le).trans
      rw [← mul_assoc, inv, one_mul]

variable {F c} {d : UDual G → ℝ} {E : Experiments D}

variable [AtInfinity D]

theorem HatResult.boundary (h : HatResult F c d E) (ph : Kernel.Phase c) : Boundary F c where
  toRawResult := h.raw ph.zero
  toThin := thin _ (h.tie_mass ph.zero ph.continuous 1).1
  means := h.means ph.zero
  antitone := h.weighted_anti
  limit_pos := h.boundary_limit ph.zero ph.continuous
  total l := (h.tie_mass ph.zero ph.continuous l).1
  error ht l := (h.tie_mass ph.zero ph.continuous l).2 _ ht

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Read

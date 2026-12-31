module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Read.Raw
import OAI.NumberTheory.Langlands.SU2.PoissonTransform

/-!
# Normalization and monotonicity

On every row and column the kernel averages to one. Towards tie,
the weighted kernel increases pointwise. Both follow here by
the orbit representation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Read

open MeasureTheory.Langlands

open Set Filter Topology _root_.MeasureTheory
open scoped ENNReal

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {G : Type} [Group G] [TopologicalSpace G]
variable [AtInfinity D]
open Real (exp)
variable (F : RealField D G) (c : ℝ → G)

private lemma radius {t : ℝ} (ht : 0 < t) : exp (-t/2) ∈ Ico 0 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (by linarith)⟩

private lemma poisson_inc {r s : ℝ} (hr : r ∈ Ico 0 1) (hs : s ∈ Ico 0 1)
    (le : r ≤ s) (u : SU2) :
    r * SU2.poisson r u ≤ s * SU2.poisson s u := by
  rw [SU2.poisson, SU2.poisson, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_div_iff₀ (SU2.poisson_denom_pos hr u) (SU2.poisson_denom_pos hs u)]
  have q := mul_nonneg (sub_nonneg.mpr le)
    (sub_nonneg.mpr ((mul_le_of_le_one_left hs.1 hr.2.le).trans hs.2.le))
  linarith

variable [IsTopologicalGroup G] [CompactSpace G]
variable {F c} {d : UDual G → ℝ} {E : Experiments D}

lemma HatResult.weighted_anti (h : HatResult F c d E) (l x y) :
    AntitoneOn (fun t => weighted F c t l x y) (Ioi 0) := by
  obtain ⟨a,η,_,_,_,_,pot⟩ := h.orbit x
  obtain ⟨prob,r⟩ := (pot l y _).mpr rfl
  have e {t : ℝ} (ht : 0 < t) :
      hat F c t l x y = ∫ u, SU2.poisson (exp (-t/2)) u⁻¹ ∂η l y := by
    simpa [abs_of_pos ht] using r t ht.ne' 1
  have int {t : ℝ} (ht : 0 < t) :=
    ((SU2.continuous_poisson (radius ht)).comp continuous_inv)
      |>.integrable_of_hasCompactSupport (μ := η l y) (HasCompactSupport.of_compactSpace _)
  intro s hs t ht le
  apply ENNReal.ofReal_le_ofReal
  rw [e hs, e ht, ← integral_const_mul, ← integral_const_mul]
  exact integral_mono ((int ht).const_mul _) ((int hs).const_mul _)
    (fun _ => poisson_inc (radius ht) (radius hs) (Real.exp_le_exp.mpr (by linarith)) _)

private lemma avg₀ (μ : Measure SU2) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : r ∈ Ico 0 1) :
    ∫ s, ∫ u, SU2.poisson r (u⁻¹*s) ∂μ ∂haarProb SU2 = 1 := by
  rw [integral_integral_swap]
  · simp_rw [integral_mul_left_eq_self, SU2.integral_poisson (Ico_subset_Icc_self hr)]
    simp
  · exact ((SU2.continuous_poisson hr).comp (continuous_snd.inv.mul continuous_fst))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma HatResult.hat_cont (h : HatResult F c d E) {t : ℝ} (ht : t ≠ 0) (l) :
    Continuous (fun p : G × G => hat F c t l p.1 p.2) :=
  h.continuousOn.comp_continuous
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)) (fun _ => ht)

variable [MeasurableSpace G] [BorelSpace G]

private lemma avg (h : HatResult F c d E) {t : ℝ} (ht : t ≠ 0) (l x) :
    ∫ y, hat F c t l x y ∂haarProb G = 1 := by
  obtain ⟨a,η,_,_,_,_,pot⟩ := h.orbit x
  have one (y) : ∫ s, hat F c t l (a s*x) y ∂haarProb SU2 = 1 := by
    obtain ⟨prob,r⟩ := (pot l y _).mpr rfl
    simp_rw [r t ht]
    exact avg₀ _ (radius (abs_pos.mpr ht))
  have gauge (s) :
      ∫ y, hat F c t l (a s*x) y ∂haarProb G = ∫ y, hat F c t l x y ∂haarProb G := by
    rw [← integral_mul_left_eq_self _ (a s)]
    simp [hat,mul_assoc]
  have swap := integral_integral_swap (μ := haarProb SU2) (ν := haarProb G)
    (f := fun s y => hat F c t l (a s*x) y)
    (((h.hat_cont ht l).comp
      (((a.continuous.comp continuous_fst).mul continuous_const).prodMk continuous_snd))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  simpa [gauge, one] using swap

lemma HatResult.means (h : HatResult F c d E) (z : c 0 = 1)
    {t : ℝ} (ne : t ≠ 0) (l) : Both (fun x y => ENNReal.ofReal (rawK F t l x y)) 1 := by
  have row {t : ℝ} (ne : t ≠ 0) (l x) :
      ∫⁻ y, ENNReal.ofReal (rawK F t l x y) ∂haarProb G = 1 := by
    rw [← mul_inv_cancel_left (c t) x]
    simp_rw [← h.phase z ne]
    rw [← ofReal_integral_eq_lintegral_ofReal, avg h ne, ENNReal.ofReal_one]
    · exact ((h.hat_cont ne l).comp (continuous_const.prodMk continuous_id))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact .of_forall (fun _ => (h.positive ne _ _ _).le)
  refine ⟨row ne l,fun y => ?_⟩
  simp_rw [(h.raw z).reverse t]
  exact row (neg_ne_zero.mpr ne) _ _

lemma HatResult.weighted_both (h : HatResult F c d E) (z : c 0 = 1)
    {t : ℝ} (ne : t ≠ 0) (l) : Both (weighted F c t l) (ENNReal.ofReal (exp (-t/2))) := by
  obtain ⟨row,col⟩ := h.means z ne l
  unfold Both weighted
  simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le, h.phase z ne]
  constructor
  · intro x; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, row, mul_one]
  · intro y
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_mul_left_eq_self (fun a => ENNReal.ofReal (rawK F t l a y)), col, mul_one]

private lemma climb {X : Type} [MeasurableSpace X] (μ : Measure X)
    (f : ℝ → X → ℝ≥0∞) (g : X → ℝ≥0∞)
    (hf : ∀ t > 0, Measurable (f t))
    (mono : ∀ x, AntitoneOn (fun t => f t x) (Ioi 0))
    (lim : ∀ x, Tendsto (fun t => f t x) (𝓝[>] 0) (𝓝 (g x)))
    (mass : ∀ t > 0, ∫⁻ x, f t x ∂μ = ENNReal.ofReal (exp (-t/2))) :
    (∫⁻ x, g x ∂μ = 1) ∧
    ∀ t > 0, ∫⁻ x, g x - f t x ∂μ = 1 - ENNReal.ofReal (exp (-t/2)) := by
  obtain ⟨u,dec,pos,zero⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have right : Tendsto u atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨zero,.of_forall pos⟩
  have total : ∫⁻ x, g x ∂μ = 1 := by
    refine tendsto_nhds_unique (lintegral_tendsto_of_tendsto_of_monotone
      (f := fun n => f (u n)) (fun n => (hf _ (pos _)).aemeasurable)
      (.of_forall fun x _ _ le => mono x (pos _) (pos _) (dec.antitone le))
      (.of_forall fun x => (lim x).comp right)) ?_
    simp_rw [mass _ (pos _)]
    simpa using ENNReal.tendsto_ofReal (zero.neg.div_const 2).rexp
  refine ⟨total, fun t ht => ?_⟩
  have le (x) : f t x ≤ g x := ge_of_tendsto ((lim x).comp right)
    ((zero.eventually (gt_mem_nhds ht)).mono fun _ hu => mono x (pos _) ht hu.le)
  rw [lintegral_sub (hf t ht) (by rw [mass t ht]; simp) (.of_forall le), total, mass t ht]

lemma HatResult.tie_mass (h : HatResult F c d E) (z : c 0 = 1) (cc : Continuous c) (l) :
    Both (tie F l) 1 ∧
    ∀ t > 0, Both (fun x y => tie F l x y - weighted F c t l x y)
      (1 - ENNReal.ofReal (exp (-t/2))) := by
  have cw (t) (ht : 0 < t) :
      Continuous (fun p : G × G => weighted F c t l p.1 p.2) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul (h.hat_cont ht.ne' l))
  have row (x) := climb (haarProb G) (fun t => weighted F c t l x) (tie F l x)
    (fun t ht => ((cw t ht).comp (continuous_const.prodMk continuous_id)).measurable)
    (h.weighted_anti l x) (h.boundary_limit z cc l x)
    (fun _ ht => (h.weighted_both z ht.ne' l).1 x)
  have col (y) := climb (haarProb G) (fun t x => weighted F c t l x y) (fun x => tie F l x y)
    (fun t ht => ((cw t ht).comp (continuous_id.prodMk continuous_const)).measurable)
    (fun x => h.weighted_anti l x y) (fun x => h.boundary_limit z cc l x y)
    (fun _ ht => (h.weighted_both z ht.ne' l).2 y)
  exact ⟨⟨fun x => (row x).1, fun y => (col y).1⟩, fun t ht =>
    ⟨fun x => (row x).2 t ht, fun y => (col y).2 t ht⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Read

module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open Filter Topology MeasureTheory
open scoped ENNReal

variable {G Γ : Type} [Group Γ] [Group G] [TopologicalSpace G]
  [MeasurableSpace G]

/-- A positive partition of unity on each orbit. -/
structure Carpet (p : Γ →* G) where
  w : G → ℝ≥0∞
  meas : Measurable w
  pos (x : G) : w x ≠ 0
  total (x : G) : ∑' γ, w (p γ * x) = 1

variable [Countable Γ] [BorelSpace G] [IsTopologicalGroup G]

namespace Carpet

lemma exists_carpet [T2Space G] [SigmaCompactSpace G] (p : Γ →* G)
    (hd : ∀ C : Set G, IsCompact C → (p ⁻¹' C).Finite) : Nonempty (Carpet p) := by
  -- Normalize a weight along each orbit
  let T (f : G → ℝ≥0∞) x := ∑' γ, f (p γ * x)
  let N (f : G → ℝ≥0∞) x := f x / T f x
  have nm (f) (h : Measurable f) : Measurable (N f) :=
    h.div (Measurable.tsum fun γ =>
      h.comp (continuous_const.mul continuous_id').measurable)
  have total f x : T (N f) x = T f x / T f x := by
    have eqn (γ : Γ) : T f (p γ * x) = T f x := by
      simpa [T, mul_assoc] using (Equiv.mulRight γ).tsum_eq (fun δ => f (p δ * x))
    change (∑' γ, f (p γ * x) / _) = _
    simp only [eqn, div_eq_mul_inv, ENNReal.tsum_mul_right]
    rfl

  -- Start with normalized indicator weights of a compact cover
  obtain ⟨C, hc, hall⟩ := isSigmaCompact_univ (X := G)
  let I i := (C i).indicator (fun _ => (1 : ℝ≥0∞))
  have fin (i) (x) : T (I i) x ≠ ∞ := by
    have h := hd _ ((hc i).image (f := fun y => y * x⁻¹) (by fun_prop))
    unfold T
    rw [tsum_eq_sum (s := h.toFinset)]
    · rw [ENNReal.sum_ne_top]
      intro γ _
      by_cases hγ : p γ * x ∈ C i <;> simp [I, hγ]
    · intro γ hγ
      apply Set.indicator_of_notMem
      intro hi
      exact hγ (h.mem_toFinset.mpr ⟨_, hi, mul_inv_cancel_right _ _⟩)

  -- Mix geometrically and normalize once more
  let r : ℝ≥0∞ := 2⁻¹
  let f x := ∑' i : ℕ, N (I i) x * r ^ i
  have mf : Measurable f := Measurable.tsum fun i =>
    (nm _ (measurable_const.indicator (hc i).measurableSet)).mul_const _
  have pf x : 0 < f x := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hall.symm ▸ Set.mem_univ x)
    refine lt_of_lt_of_le ?_ (ENNReal.le_tsum i)
    exact ENNReal.mul_pos (ENNReal.div_pos (by simp [I, hi]) (fin i x)).ne' (by simp [r])
  have ff x : T f x ≠ ∞ := by
    simp only [T, f]
    rw [ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_right]
    change (∑' i, T (N (I i)) x * r ^ i) ≠ ∞
    refine ne_top_of_le_ne_top (b := ∑' i : ℕ, r ^ i) ?_ (ENNReal.tsum_le_tsum ?_)
    · simp [ENNReal.tsum_geometric, r]
    · intro i
      rw [total]
      exact mul_le_of_le_one_left' ENNReal.div_self_le_one
  refine ⟨N f, nm f mf, fun x => (ENNReal.div_pos (pf x).ne' (ff x)).ne', fun x => ?_⟩
  change T (N f) x = 1
  rw [total, ENNReal.div_self _ (ff x)]
  exact (lt_of_lt_of_le (pf _) (ENNReal.le_tsum (f := fun γ => f (p γ * x)) 1)).ne'

variable {p : Γ →* G} (c : Carpet p) (μ : Measure G)

@[expose] def area : Measure G := μ.withDensity c.w

omit [Countable Γ] [BorelSpace G] [IsTopologicalGroup G] in
lemma positive [μ.IsOpenPosMeasure] : (c.area μ).IsOpenPosMeasure := by
  have hab : μ ≪ c.area μ := withDensity_absolutelyContinuous' c.meas.aemeasurable
    (Eventually.of_forall c.pos)
  exact ⟨fun U ho hne hz => (ho.measure_pos μ hne).ne' (hab hz)⟩

variable [μ.IsMulLeftInvariant]

lemma sum_lintegral {f : G → ℝ≥0∞} (hf : Measurable f) :
    (∑' γ, ∫⁻ x, f (p γ * x) ∂(c.area μ)) = ∫⁻ x, f x ∂μ := by
  have term γ :
      (∫⁻ x, f (p γ * x) ∂(c.area μ)) = ∫⁻ x, c.w (p (γ⁻¹) * x) * f x ∂μ := by
    rw [area, lintegral_withDensity_eq_lintegral_mul _ c.meas (by fun_prop)]
    rw [← lintegral_mul_left_eq_self (μ := μ) _ (p γ)⁻¹]
    simp
  simp_rw [term]
  refine ((Equiv.inv Γ).tsum_eq fun γ => ∫⁻ x, c.w (p γ * x) * f x ∂μ).trans ?_
  rw [← lintegral_tsum]
  · simp_rw [ENNReal.tsum_mul_right, c.total, one_mul]
  · intro γ
    have := c.meas
    fun_prop

lemma unfold_nonneg {f : G → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, ∑' γ, f (p γ * x) ∂(c.area μ)) = ∫⁻ x, f x ∂μ := by
  rw [lintegral_tsum, c.sum_lintegral μ hf]
  exact fun γ => by fun_prop

lemma unfolds {f : G → ℂ} (hf : Measurable f) (hi : Integrable f μ) :
    Integrable (fun x => ∑' γ, f (p γ * x)) (c.area μ) ∧
    (∫ x, ∑' γ, f (p γ * x) ∂(c.area μ)) = ∫ x, f x ∂μ := by
  have habs : (∫⁻ x, ∑' γ, ‖f (p γ * x)‖ₑ ∂(c.area μ)) < ∞ :=
    lt_of_eq_of_lt (c.unfold_nonneg μ hf.enorm) hi.2
  refine ⟨⟨(Measurable.tsum (fun γ => by fun_prop)).aestronglyMeasurable,
    lt_of_le_of_lt (lintegral_mono fun _ => enorm_tsum_le_tsum_enorm) habs⟩, ?_⟩
  rw [lintegral_tsum (fun _ => by fun_prop)] at habs
  rw [integral_tsum (fun _ => Measurable.aestronglyMeasurable (by fun_prop)) habs.ne]
  let ν γ := Measure.map (p γ * ·) (c.area μ)
  have eqn : Measure.sum ν = μ := by
    refine Measure.ext_of_lintegral _ (fun F hF => ?_)
    rw [lintegral_sum_measure, ← c.sum_lintegral μ hF]
    exact tsum_congr (fun _ => lintegral_map hF (by fun_prop))
  calc
    _ = ∑' γ, ∫ x, f x ∂(ν γ) := tsum_congr fun _ =>
      (integral_map (by fun_prop) hf.aestronglyMeasurable).symm
    _ = _ := by rw [← integral_sum_measure (by simpa [eqn] using hi), eqn]

variable [μ.IsMulRightInvariant]

lemma right_nonneg {f : G → ℝ≥0∞} (hf : Measurable f)
    (hp : ∀ γ x, f (p γ * x) = f x) (g : G) :
    (∫⁻ x, f (x * g) ∂(c.area μ)) = ∫⁻ x, f x ∂(c.area μ) := by
  have := c.meas
  calc
    _ = ∫⁻ x, c.w x * f (x * g) ∂μ := lintegral_withDensity_eq_lintegral_mul μ c.meas (by fun_prop)
    _ = ∫⁻ x, c.w (x * g⁻¹) * f x ∂μ := by
      rw [← lintegral_mul_right_eq_self _ g⁻¹]
      simp
    _ = _ := by
      rw [← c.unfold_nonneg μ (by fun_prop)]
      simp_rw [hp, mul_assoc, ENNReal.tsum_mul_right, c.total, one_mul]

lemma right {f : G → ℂ} (hf : Measurable f) (hp : ∀ γ x, f (p γ * x) = f x) (g : G) :
    (∫ x, f (x * g) ∂(c.area μ)) = ∫ x, f x ∂(c.area μ) := by
  have hf' : Measurable (fun x => f (x * g)) := by fun_prop
  have eqn : Measure.map (fun x => f (x * g)) (c.area μ) = Measure.map f (c.area μ) := by
    refine Measure.ext_of_lintegral _ (fun F hF => ?_)
    rw [lintegral_map hF hf', lintegral_map hF hf]
    exact c.right_nonneg μ (hF.comp hf) (fun γ x => congrArg F (hp γ x)) g
  refine (integral_map hf'.aemeasurable measurable_id.aestronglyMeasurable).symm.trans ?_
  rw [eqn]
  exact integral_map hf.aemeasurable measurable_id.aestronglyMeasurable

end Carpet

end OAI.NumberTheory.RankCircuits.LT.Kernel

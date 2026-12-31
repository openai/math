module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Test

/-!
# Frame probes

A frame consists of a finite tuple of columns. Its labels a.e. meet
compactness or spanning conditions. Predicted lengths are tested
on integer rows; we need density after scaling.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open Set MeasureTheory Filter
open scoped Topology

variable {d V : Type} [Fintype d] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def rowEval (y : d → V) : (d → ℝ) →ₗ[ℝ] V where
  toFun x := ∑ i, x i • y i
  map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [mul_smul, Finset.smul_sum]

@[simp] theorem rowEval_cast (x : d → ℤ) (y : d → V) :
    rowEval y (fun i => (x i : ℝ)) = combo x y := by
  simp [rowEval, combo, Int.cast_smul_eq_zsmul]

@[fun_prop] theorem continuous_rowEval {X : Type*} [TopologicalSpace X]
    {f : X → (d → V)} {g : X → d → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a => rowEval (f a) (g a) :=
  continuous_finsetSum _ fun _ _ => by fun_prop

theorem rowEval_surjective {y : d → V} (h : Submodule.span ℝ (range y) = ⊤) :
    Function.Surjective (rowEval y) := by
  classical
  rw [← LinearMap.range_eq_top, eq_top_iff, ← h]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨Pi.single i 1, by simp [rowEval, Pi.single_apply]⟩

/-- Columns in unary gauge coordinates. -/
def sample (a : (d → V) × Rotation V) : (d → ℝ) →ₗ[ℝ] V :=
  a.2⁻¹.toLinearEquiv.toLinearMap.comp (rowEval a.1)

theorem sample_apply (a : (d → V) × Rotation V) (x) :
    sample a x = a.2⁻¹ (rowEval a.1 x) := rfl

theorem sample_surjective {a : (d → V) × Rotation V}
    (h : Submodule.span ℝ (range a.1) = ⊤) : Function.Surjective (sample a) :=
  a.2⁻¹.surjective.comp (rowEval_surjective h)

@[fun_prop] theorem continuous_sample {X : Type*} [TopologicalSpace X]
    {f : X → (d → V) × Rotation V} {g : X → d → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a => sample (f a) (g a) :=
  (Rotation.continuous_clm.comp hf.snd.inv).clm_apply (continuous_rowEval hf.fst hg)

section

variable {Y Y' G : Type} [Group G]

/-- Relative label from two enriched labels. -/
def rel (a : (Y × G) × (Y' × G)) : (Y × Y') × G :=
  ((a.1.1, a.2.1), a.1.2 * a.2.2⁻¹)

@[fun_prop] theorem continuous_rel [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace Y] [TopologicalSpace Y'] :
    Continuous (rel (Y := Y) (Y' := Y') (G := G)) := by unfold rel; fun_prop

@[fun_prop] theorem measurable_rel [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    [MeasurableSpace Y] [MeasurableSpace Y'] :
    Measurable (rel (Y := Y) (Y' := Y') (G := G)) := by unfold rel; fun_prop

end

theorem rel_norm (u v : Rotation V) (x y : V) :
    ‖x + (u * v⁻¹) y‖ = ‖u⁻¹ x + v⁻¹ y‖ := by
  rw [← u.norm_map (u⁻¹ x + v⁻¹ y), map_add]
  rw [show u (u⁻¹ x) = x from u.apply_symm_apply x]; rfl

theorem rel_inner (u v : Rotation V) (x y : V) :
    inner ℝ x ((u * v⁻¹) y) = inner ℝ (u⁻¹ x) (v⁻¹ y) := by
  rw [← u.inner_map_map (u⁻¹ x), show u (u⁻¹ x) = x from u.apply_symm_apply x]; rfl

def probe (j : (d → ℤ) × ℕ) : d → ℝ :=
  (j.2 : ℝ)⁻¹ • fun i => (j.1 i : ℝ)

omit [Fintype d] in
theorem denseRange_probe : DenseRange (probe (d := d)) := by
  intro x
  let y (n : ℕ) (i : d) : ℤ := ⌊(n : ℝ) * x i⌋
  refine mem_closure_of_tendsto (f := fun n => probe (y n, n)) (b := atTop)
    (tendsto_pi_nhds.mpr ?_) (.of_forall fun _ => mem_range_self _)
  intro i
  have h : Tendsto (fun n : ℕ => x i - (n : ℝ)⁻¹) atTop (𝓝 (x i)) := by
    simpa using tendsto_const_nhds (x := x i) |>.sub
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    change _ ≤ (n : ℝ)⁻¹ * y n i
    rw [le_inv_mul_iff₀ (by positivity), mul_sub, mul_inv_cancel₀ (by positivity)]
    exact (Int.sub_one_lt_floor _).le
  · filter_upwards [eventually_gt_atTop 0] with n hn
    change (n : ℝ)⁻¹ * y n i ≤ x i
    exact (inv_mul_le_iff₀ (by positivity)).mpr (Int.floor_le _)

theorem denseRange_sample_probe {a : (d → V) × Rotation V}
    (h : Submodule.span ℝ (range a.1) = ⊤) :
    DenseRange fun j => sample a (probe j) :=
  (sample_surjective h).denseRange.comp denseRange_probe
    (continuous_sample continuous_const continuous_id)

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec

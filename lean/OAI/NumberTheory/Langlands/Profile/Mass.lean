module

public import OAI.NumberTheory.Langlands.Profile.Basic

/-! Mass and the L¹ pseudometric. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace OAI.NumberTheory.Langlands.Profile

open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

variable (f g h : Profile G)

@[simp] theorem mass_zero : (0 : Profile G).mass = 0 := integral_zero _ _

@[simp] theorem mass_nonneg : 0 ≤ f.mass := integral_nonneg f.nonneg

@[gcongr] theorem mass_le_mass {f g : Profile G} (h : f ≤ g) : f.mass ≤ g.mass :=
  integral_mono f.integrable g.integrable h

@[simp] theorem mass_add : (f + g).mass = f.mass + g.mass :=
  integral_add f.integrable g.integrable

@[simp] theorem mass_smul (c : ℝ≥0) : (c • f).mass = (c : ℝ) * f.mass :=
  integral_const_mul _ _

def massLinear : Profile G →ₗ[ℝ≥0] ℝ where
  toFun := mass
  map_add' := mass_add
  map_smul' c f := mass_smul f c

@[simp] theorem mass_sum {ι : Type*} (s : Finset ι) (f : ι → Profile G) :
    (∑ i ∈ s, f i).mass = ∑ i ∈ s, (f i).mass :=
  map_sum massLinear _ _

@[simp] theorem mass_nsmul (n : ℕ) : (n • f).mass = n • f.mass := map_nsmul massLinear _ _

section
omit [Group G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem sup_add_inf : (f ⊔ g) + (f ⊓ g) = f + g :=
  ext fun x ↦ max_add_min (f x) (g x)

theorem sub_add_eq_sup : (f - g) + g = f ⊔ g := by
  ext x
  rw [add_apply, sub_apply, sup_add, sub_add_cancel, zero_add, sup_apply]

theorem sub_add_inf : (f - g) + (f ⊓ g) = f := by
  apply add_right_cancel (b := g)
  rw [add_right_comm, sub_add_eq_sup, sup_add_inf]

end

theorem mass_sup_add_mass_inf : (f ⊔ g).mass + (f ⊓ g).mass = f.mass + g.mass := by
  rw [← mass_add, sup_add_inf, mass_add]

theorem mass_sub : (f - g).mass = f.mass - (f ⊓ g).mass := by
  rw [eq_sub_iff_add_eq, ← mass_add, sub_add_inf]

theorem mass_sub_of_le {f g : Profile G} (h : g ≤ f) :
    (f - g).mass = f.mass - g.mass := by rw [mass_sub, inf_eq_right.mpr h]

theorem mass_sup : (f ⊔ g).mass = (f - g).mass + g.mass := by
  rw [← mass_add, sub_add_eq_sup]

theorem mass_sup_le_add : (f ⊔ g).mass ≤ f.mass + g.mass :=
  (le_add_of_nonneg_right (mass_nonneg _)).trans (mass_sup_add_mass_inf ..).le

theorem mass_sub_triangle :
    (f - h).mass ≤ (f - g).mass + (g - h).mass := by
  rw [← mass_add]
  apply mass_le_mass
  rw [tsub_le_iff_right, add_assoc, sub_add_eq_sup]
  exact (le_sup_left.trans (sub_add_eq_sup f g).ge).trans (by gcongr; exact le_sup_left)

theorem mass_eq_zero_iff : f.mass = 0 ↔ f.toFun =ᵐ[kappa G] 0 :=
  integral_eq_zero_iff_of_nonneg f.nonneg f.integrable

theorem mass_sub_eq_zero_iff : (f - g).mass = 0 ↔ f.toFun ≤ᵐ[kappa G] g.toFun := by
  rw [mass_eq_zero_iff]
  refine eventually_congr (.of_forall fun x ↦ ?_)
  simp

theorem mass_restrict {s : Set (TimeGroup G)} (hs : MeasurableSet s) :
    (f.restrict hs).mass = ∫ x in s, f x ∂(kappa G) :=
  integral_indicator hs

theorem mass_strip {s : Set (TimeGroup G)} (hs : MeasurableSet s)
    (hc : IsCompact (closure s)) (c : ℝ≥0) :
    (strip hs hc c).mass = (kappa G).real s * c := by
  rw [mass, coe_strip, integral_indicator hs, setIntegral_const, smul_eq_mul]

theorem isometry_toL1 : Isometry (toL1 (G := G)) := fun _ _ ↦ rfl

theorem dist_eq : dist f g = ∫ x, ‖f x - g x‖ ∂(kappa G) := by
  change dist f.toL1 g.toL1 = ∫ x, ‖(f.toFun - g.toFun) x‖ ∂(kappa G)
  rw [dist_eq_norm, toL1, toL1, ← Integrable.toL1_sub,
    Integrable.norm_toL1_eq_lintegral_enorm, integral_norm_eq_lintegral_enorm]
  exact (f.integrable.sub g.integrable).aestronglyMeasurable

theorem dist_eq_mass_sub_add : dist f g = (f - g).mass + (g - f).mass := by
  rw [dist_eq, ← mass_add, mass]
  congr 1
  ext x
  rw [Real.norm_eq_abs, add_apply, sub_apply, sub_apply]
  rcases le_total (f x) (g x) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr h),
      max_eq_left (sub_nonneg.mpr h), zero_add, neg_sub]
  · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr h),
      max_eq_right (sub_nonpos.mpr h), add_zero]

theorem dist_eq_mass_sup_sub_inf : dist f g = (f ⊔ g).mass - (f ⊓ g).mass := by
  rw [dist_eq_mass_sub_add, mass_sup, mass_sub g f, inf_comm g, add_sub_assoc]

theorem mass_sub_le_dist : (f - g).mass ≤ dist f g := by
  rw [dist_eq_mass_sub_add]
  exact le_add_of_nonneg_right (mass_nonneg _)

theorem dist_of_le {f g : Profile G} (h : f ≤ g) : dist f g = g.mass - f.mass := by
  rw [dist_eq_mass_sup_sub_inf, sup_eq_right.mpr h, inf_eq_left.mpr h]

@[simp] theorem dist_zero_left : dist 0 f = f.mass := by
  rw [dist_of_le (show 0 ≤ f from bot_le), mass_zero, sub_zero]

@[simp] theorem dist_zero_right : dist f 0 = f.mass := by rw [dist_comm, dist_zero_left]

theorem lipschitzWith_mass : LipschitzWith 1 (mass (G := G)) := by
  refine LipschitzWith.of_le_add fun f g ↦ ?_
  simpa [add_comm] using dist_triangle f g 0

@[fun_prop] theorem continuous_mass : Continuous (mass (G := G)) :=
  lipschitzWith_mass.continuous

theorem dist_eq_zero_iff :
    dist f g = 0 ↔ f.toFun =ᵐ[kappa G] g.toFun := by
  rw [dist_eq]
  refine (integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _)
    ((f.integrable.sub g.integrable).norm)).trans ?_
  exact eventually_congr (.of_forall (fun _ ↦ norm_eq_zero.trans sub_eq_zero))

@[fun_prop] theorem continuous_toL1 : Continuous (toL1 (G := G)) :=
  isometry_toL1.continuous

theorem isInducing_toL1 : Topology.IsInducing (toL1 (G := G)) :=
  isometry_toL1.isUniformInducing.isInducing

theorem coeFn_toL1 : f.toL1 =ᵐ[kappa G] f.toFun := f.integrable.coeFn_toL1

@[simp] theorem toL1_add : (f + g).toL1 = f.toL1 + g.toL1 :=
  Integrable.toL1_add _ _ _ _

@[simp] theorem toL1_smul (c : ℝ≥0) : (c • f).toL1 = (c : ℝ) • f.toL1 :=
  Integrable.toL1_smul _ f.integrable (c : ℝ)

@[simp] theorem toL1_sup : (f ⊔ g).toL1 = f.toL1 ⊔ g.toL1 := by
  apply Lp.ext
  exact (coeFn_toL1 _).trans ((Lp.coeFn_sup ..).trans (f.coeFn_toL1.sup g.coeFn_toL1)).symm

@[simp] theorem toL1_inf : (f ⊓ g).toL1 = f.toL1 ⊓ g.toL1 := by
  apply Lp.ext
  exact (coeFn_toL1 _).trans ((Lp.coeFn_inf ..).trans (f.coeFn_toL1.inf g.coeFn_toL1)).symm

theorem toL1_sub : (f - g).toL1 = (f.toL1 ⊔ g.toL1) - g.toL1 := by
  rw [eq_sub_iff_add_eq, ← toL1_add, sub_add_eq_sup, toL1_sup]

instance : ContinuousAdd (Profile G) where
  continuous_add := by
    rw [isInducing_toL1.continuous_iff]
    simp only [Function.comp_def, toL1_add]
    fun_prop

instance : ContinuousSup (Profile G) where
  continuous_sup := by
    rw [isInducing_toL1.continuous_iff]
    simp only [Function.comp_def, toL1_sup]
    fun_prop

instance : ContinuousInf (Profile G) where
  continuous_inf := by
    rw [isInducing_toL1.continuous_iff]
    simp only [Function.comp_def, toL1_inf]
    fun_prop

instance : ContinuousSub (Profile G) where
  continuous_sub := by
    rw [isInducing_toL1.continuous_iff]
    simp only [Function.comp_def, toL1_sub]
    fun_prop

instance : ContinuousSMul ℝ≥0 (Profile G) where
  continuous_smul := by
    rw [isInducing_toL1.continuous_iff]
    simp only [Function.comp_def, toL1_smul]
    fun_prop

theorem dist_eq_norm_sub_toL1 : dist f g = ‖f.toL1 - g.toL1‖ :=
  dist_eq_norm f.toL1 g.toL1

theorem dist_sup_le : dist (f ⊔ h) (g ⊔ h) ≤ dist f g := by
  rw [dist_eq_norm_sub_toL1, dist_eq_norm_sub_toL1, toL1_sup, toL1_sup]
  exact norm_sup_sub_sup_le_norm ..

theorem dist_inf_le : dist (f ⊓ h) (g ⊓ h) ≤ dist f g := by
  rw [dist_eq_norm_sub_toL1, dist_eq_norm_sub_toL1, toL1_inf, toL1_inf]
  exact norm_inf_sub_inf_le_norm ..

theorem dist_smul (c : ℝ≥0) : dist (c • f) (c • g) = c * dist f g := by
  rw [dist_eq_norm_sub_toL1, dist_eq_norm_sub_toL1, toL1_smul, toL1_smul, ← smul_sub, norm_smul,
    Real.norm_of_nonneg c.coe_nonneg]

theorem dist_add : dist (f + h) (g + h) = dist f g := by
  rw [dist_eq_norm_sub_toL1, dist_eq_norm_sub_toL1, toL1_add, toL1_add, add_sub_add_right_eq_sub]

theorem tendsto_of_dominated {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : Profile G} {u : ι → Profile G} (b : Profile G)
    (h : ∀ᵐ x ∂kappa G, Tendsto (fun i ↦ u i x) l (𝓝 (f x)))
    (hb : ∀ᶠ i in l, u i ≤ b) : Tendsto u l (𝓝 f) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_eq]
  rw [← show (∫ _x, (0 : ℝ) ∂kappa G) = 0 from integral_zero _ _]
  apply tendsto_integral_filter_of_dominated_convergence (b + f : Profile G)
  · exact .of_forall fun i ↦ ((u i).integrable.sub f.integrable).norm.aestronglyMeasurable
  · refine hb.mono fun i hi ↦ .of_forall fun x ↦ ?_
    rw [norm_norm, add_apply]
    refine (norm_sub_le ..).trans ?_
    rw [norm_apply, norm_apply]
    gcongr
    exact hi x
  · exact integrable _
  · exact h.mono fun x hx ↦ by simpa using (hx.sub_const (f x)).norm

end OAI.NumberTheory.Langlands.Profile

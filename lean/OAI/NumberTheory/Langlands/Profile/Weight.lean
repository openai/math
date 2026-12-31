module

public import OAI.NumberTheory.Langlands.Profile.Mass

/-! Weighting, moment, profile-signal conversion. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace OAI.NumberTheory.Langlands.Profile

open TimeGroup

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]

section
variable (f g : Profile G) (s t : ℝ)

@[simp] theorem support_weight : support (f.weight s) = support f := by
  ext
  simp

@[simp] theorem support_signal : support f.signal = support f := support_weight ..
@[simp] theorem support_profile : support f.profile = support f := support_weight ..

@[simp] theorem weight_weight : (f.weight s).weight t = f.weight (s+t) := by
  ext x
  rw [weight_apply, weight_apply, weight_apply, ← mul_assoc, ← Real.exp_add, add_comm,
    add_mul]

@[simp] theorem weight_time_zero : f.weight 0 = f := by ext x; simp

@[simp] theorem weight_zero : (0 : Profile G).weight s = 0 := by ext x; simp

@[simp] theorem weight_add : (f + g).weight s = f.weight s + g.weight s := by
  ext x
  simp [mul_add]

@[simp] theorem weight_smul (c : ℝ≥0) : (c • f).weight s = c • f.weight s := by
  ext x
  simp [mul_left_comm]

def weightOrderIso (s : ℝ) : Profile G ≃o Profile G where
  toFun f := f.weight s
  invFun f := f.weight (-s)
  left_inv f := by simp
  right_inv f := by simp
  map_rel_iff' := by
    intro f g
    simp only [Equiv.coe_fn_mk, le_def, weight_apply, mul_le_mul_iff_right₀ (Real.exp_pos _)]

@[simp] theorem weight_le_weight_iff : f.weight s ≤ g.weight s ↔ f ≤ g :=
  (weightOrderIso s).le_iff_le

@[simp] theorem weight_sup : (f ⊔ g).weight s = f.weight s ⊔ g.weight s :=
  (weightOrderIso s).map_sup f g

@[simp] theorem weight_inf : (f ⊓ g).weight s = f.weight s ⊓ g.weight s :=
  (weightOrderIso s).map_inf f g

@[simp] theorem signal_profile : f.profile.signal = f :=
  by simp [signal, profile, neg_div]

@[simp] theorem signal_zero : (0 : Profile G).signal = 0 :=
  weight_zero ..

@[simp] theorem signal_add : (f + g).signal = f.signal + g.signal :=
  weight_add ..

@[simp] theorem signal_smul (c : ℝ≥0) : (c • f).signal = c • f.signal :=
  weight_smul ..

@[simp] theorem signal_le_iff : f.signal ≤ g.signal ↔ f ≤ g :=
  weight_le_weight_iff ..

@[simp] theorem signal_sup : (f ⊔ g).signal = f.signal ⊔ g.signal :=
  weight_sup ..

@[simp] theorem signal_inf : (f ⊓ g).signal = f.signal ⊓ g.signal :=
  weight_inf ..

@[simp] theorem profile_signal : f.signal.profile = f :=
  by simp [signal, profile, neg_div]

@[simp] theorem profile_zero : (0 : Profile G).profile = 0 :=
  weight_zero ..

@[simp] theorem profile_add : (f + g).profile = f.profile + g.profile :=
  weight_add ..

@[simp] theorem profile_smul (c : ℝ≥0) : (c • f).profile = c • f.profile :=
  weight_smul ..

@[simp] theorem profile_le_iff : f.profile ≤ g.profile ↔ f ≤ g :=
  weight_le_weight_iff ..

@[simp] theorem profile_sup : (f ⊔ g).profile = f.profile ⊔ g.profile :=
  weight_sup ..

@[simp] theorem profile_inf : (f ⊓ g).profile = f.profile ⊓ g.profile :=
  weight_inf ..

end

variable [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable (f g : Profile G) (s : ℝ)

theorem moment_eq_mass_weight : f.moment = (f.weight 1).mass := by
  simp [moment, mass]

@[simp] theorem moment_zero : (0 : Profile G).moment = 0 := by simp [moment_eq_mass_weight]

@[simp] theorem moment_nonneg : 0 ≤ f.moment := by simp [moment_eq_mass_weight]

@[gcongr] theorem moment_le_moment {f g : Profile G} (h : f ≤ g) : f.moment ≤ g.moment := by
  rw [moment_eq_mass_weight, moment_eq_mass_weight]
  exact mass_le_mass ((weight_le_weight_iff ..).mpr h)

@[simp] theorem moment_add : (f + g).moment = f.moment + g.moment := by
  simp [moment_eq_mass_weight]

@[simp] theorem moment_smul (c : ℝ≥0) : (c • f).moment = c * f.moment := by
  simp [moment_eq_mass_weight]

theorem moment_sup_add_moment_inf :
    (f ⊔ g).moment + (f ⊓ g).moment = f.moment + g.moment := by
  rw [← moment_add, sup_add_inf, moment_add]

theorem moment_sub_of_le {f g : Profile G} (h : g ≤ f) :
    (f - g).moment = f.moment - g.moment := by
  rw [eq_sub_iff_add_eq, ← moment_add, tsub_add_cancel_of_le h]

theorem dist_weight_le (C : ℝ)
    (h : ∀ x ∈ support f ∪ support g, Real.exp (s * x.1.toAdd) ≤ C) :
    dist (f.weight s) (g.weight s) ≤ C * dist f g := by
  rw [dist_eq, dist_eq, ← integral_const_mul]
  refine integral_mono (((f.weight s).integrable.sub (g.weight s).integrable).norm)
    ((f.integrable.sub g.integrable).norm.const_mul C) fun x ↦ ?_
  change ‖f.weight s x - g.weight s x‖ ≤ C * ‖f x - g x‖
  rw [weight_apply, weight_apply, ← mul_sub, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  by_cases hx : x ∈ support f ∪ support g
  · exact mul_le_mul_of_nonneg_right (h x hx) (norm_nonneg _)
  · simp at hx
    simp [hx]

variable {K : Set (TimeGroup G)}

theorem continuousOn_weight (hK : IsCompact K) :
    ContinuousOn (fun f : Profile G ↦ f.weight s) {f | support f ⊆ K} := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image (f := fun x ↦ Real.exp (s * x.1.toAdd)) (by fun_prop)
  refine (LipschitzOnWith.of_dist_le_mul (K := C.toNNReal) ?_).continuousOn
  intro f hf g hg
  exact dist_weight_le f g s _ fun _ hx ↦
    (hC (mem_image_of_mem _ (union_subset hf hg hx))).trans (le_max_left _ _)

theorem continuousOn_signal (hK : IsCompact K) :
    ContinuousOn signal {f | support f ⊆ K} :=
  continuousOn_weight _ hK

theorem continuousOn_profile (hK : IsCompact K) :
    ContinuousOn profile {f | support f ⊆ K} :=
  continuousOn_weight _ hK

theorem continuousOn_moment (hK : IsCompact K) :
    ContinuousOn moment {f | support f ⊆ K} := by
  rw [show moment = mass ∘ (fun f : Profile G ↦ f.weight 1) from
    funext moment_eq_mass_weight]
  exact continuous_mass.comp_continuousOn (continuousOn_weight _ hK)

end OAI.NumberTheory.Langlands.Profile

module

public import OAI.NumberTheory.Langlands.Profile.Lower
public import OAI.NumberTheory.Langlands.Profile.Zoom

/-! Transport of the lower envelope. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal NNReal

namespace Profile

open TimeGroup

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G]

variable {f g : Profile G}

omit [Group G] [IsTopologicalGroup G] in
theorem lower_comp_div (e : TimeGroup G ≃ₜ TimeGroup G)
    {d : TimeGroup G → ℝ} (hd : Continuous d) (hpos : ∀ x, 0 < d x)
    (hg : ∀ x, g x = f (e x) / d x) (x : TimeGroup G) :
    g.lower x = f.lower (e x) / d x := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨b, hb, hb'⟩ := lt_lower_iff.mp h
    obtain ⟨a, ha, ha'⟩ := exists_between ((div_lt_iff₀ (hpos x)).mp hb)
    have hev : ∀ᶠ y in 𝓝 x, a < b * d y :=
      (continuous_const.mul hd).continuousAt.eventually (lt_mem_nhds ha')
    have hb'' : ∀ᶠ y in 𝓝 x, a ≤ f (e y) := by
      filter_upwards [hb', hev] with y hy ha
      rw [hg] at hy
      exact ha.le.trans ((le_div_iff₀ (hpos y)).mp hy)
    have h : ∀ᶠ y in 𝓝 (e x), a ≤ f y := by
      rw [← e.map_nhds_eq]
      exact hb''
    exact lt_irrefl _ (lt_lower_iff.mpr ⟨a, ha, h⟩)
  · by_contra! h
    obtain ⟨a, ha, ha'⟩ := lt_lower_iff.mp ((lt_div_iff₀ (hpos x)).mp h)
    obtain ⟨b, hb, hb'⟩ := exists_between ((lt_div_iff₀ (hpos x)).mpr ha)
    have hev : ∀ᶠ y in 𝓝 x, b * d y < a :=
      (continuous_const.mul hd).continuousAt.eventually
        (gt_mem_nhds ((lt_div_iff₀ (hpos x)).mp hb'))
    apply lt_irrefl (g.lower x)
    refine lt_lower_iff.mpr ⟨b, hb, ?_⟩
    filter_upwards [hev, e.continuous.continuousAt.eventually ha'] with y hy hy'
    rw [hg]
    exact (le_div_iff₀ (hpos y)).mpr (hy.le.trans hy')

variable (f) (z : TimeGroup G)

@[simp] theorem lower_dual : f.dual.lower = f.lower.dual := by
  ext x
  rw [dual_apply]
  exact lower_comp_div (Homeomorph.inv _) continuous_scale scale_pos f.dual_apply x

@[simp] theorem lower_zoom : (f.zoom z).lower = f.lower.zoom z := by
  ext x
  rw [zoom_apply]
  exact lower_comp_div (Homeomorph.mulLeft z⁻¹) continuous_const (fun _ ↦ scale_pos z)
    (f.zoom_apply z) x

omit [Group G] [IsTopologicalGroup G] in
theorem lower_comp (e : TimeGroup G ≃ₜ TimeGroup G) (hg : ∀ x, g x = f (e x))
    (x : TimeGroup G) : g.lower x = f.lower (e x) := by
  rw [lower_comp_div e continuous_const (fun _ ↦ zero_lt_one)
    (fun x ↦ show g x = f (e x) / 1 from by rw [div_one, hg]), div_one]

@[simp] theorem lower_right : (f.right z).lower = f.lower.right z :=
  ext (lower_comp f (Homeomorph.mulRight z⁻¹) (fun _ ↦ rfl))

@[simp] theorem lower_left : (f.left z).lower = f.lower.left z :=
  ext (lower_comp f (Homeomorph.mulLeft z⁻¹) (fun _ ↦ rfl))

@[simp] theorem lower_check : f.check.lower = f.lower.check :=
  ext (lower_comp f (Homeomorph.inv _) (fun _ ↦ rfl))

section
omit [Group G] [IsTopologicalGroup G]

@[simp] theorem lower_smul (c : ℝ≥0) : (c • f).lower = c • f.lower := by
  rcases (show (0 : ℝ≥0) ≤ c from bot_le).eq_or_lt with rfl | hc
  · simp only [zero_smul]
    exact lower_eq lowerSemicontinuous_const
  ext x
  have h (g : Profile G) (x) : (c • g) x = g x / (c : ℝ)⁻¹ := by
    rw [smul_apply, div_eq_inv_mul, inv_inv]
  rw [h]
  exact lower_comp_div (Homeomorph.refl _) continuous_const
    (fun _ ↦ inv_pos.mpr (NNReal.coe_pos.mpr hc)) (h f) x

variable (g)

@[simp] theorem lower_inf : (f ⊓ g).lower = f.lower ⊓ g.lower := by
  apply le_antisymm (le_inf (lower_mono inf_le_left) (lower_mono inf_le_right))
  exact le_lower (f.lowerSemicontinuous_lower.inf g.lowerSemicontinuous_lower)
    (inf_le_inf f.lower_le g.lower_le)

end

end Profile

end OAI.NumberTheory.Langlands

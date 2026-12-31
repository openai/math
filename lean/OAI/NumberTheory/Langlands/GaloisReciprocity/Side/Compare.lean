module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Side.Form
import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# Comparing the two lengths on a slot
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open _root_.MeasureTheory TimeGroup

namespace Side

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

private theorem comp_high_low (f : Profile G) :
    ∃ C, 0 ≤ C ∧ ∀ g : Profile G, g ≤ᵐ[kappa G] f → g.moment ≤ C * g.mass := by

  obtain ⟨c, hc⟩ := f.hasCompactSupport.bddAbove_image
    (f := fun z ↦ Real.exp z.1.toAdd) (by fun_prop)
  refine ⟨max c 0, le_max_right .., fun g h ↦ ?_⟩
  rw [Profile.moment_eq_mass_weight, Profile.mass, Profile.mass, ← integral_const_mul]
  apply integral_mono_ae (g.weight 1).integrable (g.integrable.const_mul _)
  filter_upwards [h] with z hz
  simp only [Profile.weight_apply, one_mul]
  rcases (g.nonneg_apply z).eq_or_lt with h' | h'
  · simp [← h']
  apply mul_le_mul_of_nonneg_right _ h'.le
  exact le_max_of_le_left (hc ⟨z, subset_tsupport _ ((h'.trans_le hz).ne'), rfl⟩)

theorem mass_comp (s t : Side) (f : Profile G) :
    ∃ C, 0 ≤ C ∧ ∀ g : Profile G, g ≤ᵐ[kappa G] f → s.mass g ≤ C * t.mass g := by
  by_cases h : s = t
  · exact ⟨1, zero_le_one, fun _ _ ↦ by simp [h]⟩
  have eq : s = t.flip := by cases s <;> cases t <;> simp_all
  obtain ⟨C, hC, hc⟩ := comp_high_low (t.form f)
  exact ⟨C, hC, fun g hg ↦ by
    simpa [eq] using hc (t.form g) ((t.form_ae_le ..).mpr hg)⟩

theorem mass_sub_of_ae (s : Side) {f g : Profile G} (h : g ≤ᵐ[kappa G] f) :
    s.mass (f - g) = s.mass f - s.mass g := by
  rw [← mass_form, ← mass_form s f, ← mass_form s g, form_sub, Profile.mass_sub]
  congr 1
  exact integral_congr_ae (((s.form_ae_le ..).mpr h).mono fun _ hz ↦ inf_eq_right.mpr hz)

theorem mass_comp_sub (s t : Side) (f : Profile G) :
    ∃ C, 0 ≤ C ∧ ∀ g h : Profile G, g ≤ᵐ[kappa G] h → h ≤ᵐ[kappa G] f →
      s.mass h - s.mass g ≤ C * (t.mass h - t.mass g) := by
  obtain ⟨C, hC, hc⟩ := mass_comp s t f
  refine ⟨C, hC, fun g h hg hh ↦ ?_⟩
  rw [← mass_sub_of_ae s hg, ← mass_sub_of_ae t hg]
  exact hc _ (hh.mono fun z hz ↦ le_trans ((show h - g ≤ h from tsub_le_self) z) hz)

end Side
end OAI.NumberTheory.Langlands.GaloisReciprocity

module

public import OAI.NumberTheory.Langlands.Transverse.Tails
public import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete
import OAI.NumberTheory.Langlands.OfCategoryIndependent
public import OAI.CategoryTheory.Langlands.Witness.Sample
import OAI.NumberTheory.Langlands.Meter.Cell
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Dummy summands at all widths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {r : C → ℝ} {P : PP C}

open WireSys MeasureTheory unitInterval

variable [Abel C] [Measured C] [TensorMeasured C] [LengthComplete C]


theorem dummy_label (tails : Tails (len C)) (half : ∃ X, len C X = 1/2)
    {A : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (X : C) :
    ∃ Y, len C Y = len C X ∧
      ∃ m : Meter (Sb Y) A,
        ∀ ⦃s⦄, MeasurableSet s → (len C).sb (m.cell s) = μ.real s * len C X := by
  let S := ofCategory C
  have he := funext (mass_ofCategory C)
  obtain ⟨Z,hz,m,hm⟩ := Witness.sample (S := ofCategory C) (by rwa [he]) (by rwa [he]) μ
  rw [he] at hz
  refine ⟨Z ⊗ₒ X, by rw [len_tObj, hz, one_mul], m.cyl X, fun s hs => ?_⟩
  have hl := m.measureReal_apply hs
  rw [hm, S.rk_bot, sub_zero] at hl
  change rk ((m.cyl X).cell _) = _
  rw [Meter.cyl, Meter.cell_push]
  change rk ((ofCategory C).ten.cyl X _) = _
  rw [rk_cyl, he, hl]

private theorem portion (x : ℝ) (hx : 0 ≤ x) :
    ∃ u : ℝ → I, Antitone u ∧ ∀ t, (u t : ℝ) * x = x - min x (max t 0) := by
  rcases hx.eq_or_lt with h|h
  · subst x
    exact ⟨fun _ => 0, antitone_const, by simp⟩
  refine ⟨fun t => ⟨(x - min x (max t 0)) / x, div_nonneg (sub_nonneg.mpr (min_le_left ..)) hx,
    (div_le_one h).mpr (sub_le_self _ (le_min hx (le_max_right ..)))⟩, ?_,
    fun _ => div_mul_cancel₀ _ h.ne'⟩
  intro s t le
  exact Subtype.coe_le_coe.mp (div_le_div_of_nonneg_right
    (sub_le_sub_left (min_le_min_left _ (max_le_max le le_rfl)) x) hx)

theorem dummy_lengths (tails : Tails (len C)) (half : ∃ X, len C X = 1/2) (X : C) :
    ∃ Y, len C Y = len C X ∧
      ∃ D : ℝ → Sb Y, Antitone D ∧
        ∀ t, (len C).sb (D t) = len C X - min (len C X) (max t 0) ∧
          ∃ B, IsCompl (D t) B := by
  obtain ⟨u, hu, eq⟩ := portion _ ((len C).nonneg X)
  obtain ⟨Y,hy,m,hm⟩ := dummy_label tails half (volume : Measure I) X
  refine ⟨Y, hy, fun t => m.cell (Set.Iic (u t)), ?_, ?_⟩
  · exact fun _ _ h => m.cell_mono measurableSet_Iic measurableSet_Iic
      (Set.Iic_subset_Iic.mpr (hu h))
  intro t
  refine ⟨?_, _, m.cell_isCompl measurableSet_Iic⟩
  rw [hm measurableSet_Iic, measureReal_def, volume_Iic,
    ENNReal.toReal_ofReal (u t).prop.1, eq]

end OAI.NumberTheory.Langlands.Transverse

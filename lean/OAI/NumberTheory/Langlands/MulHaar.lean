module

public import OAI.NumberTheory.Langlands.LocalFieldTime
public import OAI.MeasureTheory.Langlands.MatrixGroupMeasurable
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Normalized multiplicative Haar measure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory TopologicalSpace Set

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [MeasurableSpace K] [BorelSpace K]

private def slab : PositiveCompacts Kˣ :=
  let f (x : Kˣ) := (localTime K x).toAdd
  have hf : IsProperMap f := isProperMap_localTime K
  have hf1 : f 1 = 0 := by simp [f]
  ⟨⟨f ⁻¹' Icc (-1 / 2) (1 / 2), hf.isCompact_preimage isCompact_Icc⟩,
    1, mem_interior_iff_mem_nhds.mpr
      (hf.continuous.continuousAt (Icc_mem_nhds (by rw [hf1]; norm_num) (by rw [hf1]; norm_num)))⟩

/-- Local multiplicative Haar measure. At a nonarchimedean field the units have
mass one. At an archimedean field the time marginal is Lebesgue measure. -/
def mulHaar : Measure Kˣ := Measure.haarMeasure (slab K)

instance : (mulHaar K).IsHaarMeasure :=
  inferInstanceAs (Measure.haarMeasure (slab K)).IsHaarMeasure

theorem mulHaar_slab :
    mulHaar K ((fun x => (localTime K x).toAdd) ⁻¹' Icc (-1 / 2) (1 / 2)) = 1 :=
  Measure.haarMeasure_self (K₀ := slab K)

theorem eq_mulHaar (μ : Measure Kˣ) [μ.IsMulLeftInvariant]
    (h : μ ((fun x => (localTime K x).toAdd) ⁻¹' Icc (-1 / 2) (1 / 2)) = 1) :
    μ = mulHaar K := by
  have : μ.IsHaarMeasure :=
    Measure.isHaarMeasure_of_isCompact_nonempty_interior μ (slab K) (slab K).isCompact
      (slab K).interior_nonempty (h ▸ one_ne_zero) (h ▸ ENNReal.one_ne_top)
  exact ((Measure.haarMeasure_eq_iff (slab K) μ).mpr h).symm

end OAI.NumberTheory.Langlands

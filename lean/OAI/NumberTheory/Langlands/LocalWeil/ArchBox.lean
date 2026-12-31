module

public import OAI.NumberTheory.Langlands.LocalWeil.Weil
public import OAI.NumberTheory.Langlands.TimeGroup.LogCost
import OAI.ArithmeticGeometry.Langlands.ArchKernel.Tail
import OAI.NumberTheory.Langlands.TimeGroup.BoxLie
import OAI.NumberTheory.Langlands.LieInstance

/-! The archimedean kernel has logarithmic tails on Lie groups. -/

public section

namespace OAI.NumberTheory.Langlands.LocalWeil

open TimeGroup _root_.MeasureTheory ArithmeticGeometry.Langlands.ArchKernel
open scoped ENNReal

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]

lemma archLaw_log (p : LocalWeil K →ₜ* TimeGroup G)
    (hp : ∀ z, (p z).1 = ntime K z) :
    LogCost (fun r ↦ archLaw K (p ⁻¹' (expBox r)ᶜ)) := by
  have H : LogCost (fun r ↦ plus.map (sheet K) (p ⁻¹' (expBox r)ᶜ)) := by
    let f := (ContinuousMonoidHom.snd _ _).comp (p.comp (sheet K))
    obtain ⟨C,hC,h⟩ := circle_exp_box f
    have h0 : LogCost (fun δ ↦ plus {z | |z.1.toAdd| ≤ δ ∧ dist z.2 1 ≤ δ}ᶜ) := by
      obtain ⟨c,hc,h⟩ := plus_tail
      exact ⟨c,hc.le,h⟩
    refine (h0.shrink hC).mono fun r hr _ ↦ ?_
    have hm : MeasurableSet (p ⁻¹' (expBox r)ᶜ) :=
      ((isClosed_expBox (G := G) _).preimage (map_continuous p)).measurableSet.compl
    rw [Measure.map_apply (map_continuous _).measurable hm]
    refine measure_mono fun z hz hz' ↦ hz ?_
    obtain ⟨X,hX,he⟩ := h z _ hz'.1 hz'.2
    rw [show C * (r / C) = r by field_simp] at hX
    refine ⟨?_, X,hX,he⟩
    rw [hp, ntime_sheet]
    exact hz'.1.trans (div_le_self hr.le hC)
  unfold archLaw
  split
  · have M : LogCost (fun r ↦ minus.map (sheetJ K) (p ⁻¹' (expBox r)ᶜ)) :=
      (LogCost.const (measure_lt_top _ Set.univ)).mono fun _ _ _ ↦ measure_mono (Set.subset_univ _)
    simp only [Measure.smul_apply, Measure.add_apply, smul_eq_mul]
    exact (H.add M).mul (ENNReal.inv_lt_top.mpr (by norm_num))
  · exact H

end OAI.NumberTheory.Langlands.LocalWeil

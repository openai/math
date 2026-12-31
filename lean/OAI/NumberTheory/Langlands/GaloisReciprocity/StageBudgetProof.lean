module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.StageBudget
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveHave
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.ArtinBound
import OAI.NumberTheory.Langlands.LField.Closure

/-! Stage budgets from mesh and discriminant estimates. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open _root_.MeasureTheory FundamentalCurve LieQuotient Analysis.Langlands.Energy

theorem stageBudget_of_artinBound [HaveWave] [HaveMesh] {B : Base} [B.Valid]
    {T : Tower B} [T.Valid] [Wave.ArtinBound T.K] (q : LieQuotient T.K) :
    ∃ C, StageBudget q C := by
  obtain ⟨b,hb,H⟩ := Wave.ArtinBound.bound (K := T.K) 1
  obtain ⟨A,C,ha,_,H'⟩ := HaveMesh.lie q (b + 1)
  refine ⟨max C 1, le_max_right _ _, ?_, ?_⟩
  · exact fun c h ↦ ⟨fun hc ↦ ((H' h).mesh.budget hc).mono le_rfl (le_max_left ..)⟩
  · intro c h F hf
    have hrd := PNT.logRD_nonneg F
    suffices he : MeshArtinLaw c.sky.energy (projOfLE h) (toArtin hf) (PNT.logRD F) C from
      ⟨fun hc ↦ (he.budget hc).mono le_rfl (le_max_left ..)⟩
    refine (H' h).artin (toArtin hf) _ hrd ?_
    let S : Set (TimeGroup c.q.G) := {z | |z.1.toAdd| ≤ 1 ∧ toArtin hf z.2 ≠ 1}
    have hs : MeasurableSet S := by
      change MeasurableSet ({z : TimeGroup c.q.G | |z.1.toAdd| ≤ 1} ∩
        {z | toArtin hf z.2 = 1}ᶜ)
      exact (measurableSet_le (by fun_prop) measurable_const).inter
        (isClosed_eq ((map_continuous _).comp continuous_snd)
          continuous_const).measurableSet.compl
    have he : TimeGroup.map c.q.proj ⁻¹' S = {z | |z.1.toAdd| ≤ 1 ∧ z.2 ∉ KF T.K F.base} := by
      ext z
      change (|z.1.toAdd| ≤ 1 ∧ toArtin hf (c.q.proj z.2) ≠ 1) ↔ _
      rw [toArtin_proj, GalCompact.artin_apply, Ne, F.proj_eq_one,
          Set.mem_ofPred, mem_KF]
      change _ ↔ _ ∧ (GalCompact.gal T.K) z.2 ∉ F.base.range
      rw [LField.range_base]
      rfl
    rw [← (Tower.push c.q).omega_eq,
      mapOffOne_apply (map_continuous _).measurable hs (fun H ↦ H.2 (map_one _)), he]
    refine (H F.base).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ (b + 1) * (1 + PNT.logRD F) := by nlinarith
      _ ≤ _ := by gcongr

end OAI.NumberTheory.Langlands.GaloisReciprocity

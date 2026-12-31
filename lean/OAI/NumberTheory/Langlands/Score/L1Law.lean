module

public import OAI.NumberTheory.Langlands.ScoreLaw
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.Score.GapIntegral

/-!
# Moment criterion for indicator pairing
-/

namespace OAI.NumberTheory.Langlands.Score

open _root_.MeasureTheory

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

private lemma integ_cut {Ω : Type*} [MeasurableSpace Ω] [Preorder Ω] {D : Grid Ω L}
    {F : Score L} {f : Ω → ℝ} (r : D.Realizes F f) {s} (hs : UpperEvent s)
    (h : Integrable id (F.cutLaw (D.cut s))) :
    Integrable (fun p => p.1 * p.2) ((ind (D.cut s)).pairLaw F) := by
  rw [r.cutLaw hs] at h
  have hs' : Integrable f (D.law.restrict s) := h.comp_measurable r.meas
  have u := D.realizes_ind hs
  rw [u.pairLaw r, integrable_map_measure
    (show Measurable (fun p : ℝ × ℝ => p.1 * p.2) by fun_prop).aestronglyMeasurable
    (u.meas.prodMk r.meas).aemeasurable]
  refine ((integrable_indicator_iff hs.meas).mpr hs').congr (.of_forall fun x => ?_)
  by_cases hx : x ∈ s <;> simp [hx]

private lemma via_cut (F : Score L) (x : L) :
    Integrable id (F.cutLaw x) → Integrable (fun p => p.1 * p.2) ((ind x).pairLaw F) := by
  have r := (ind x).realizes_fst F
  have h := integ_cut ((ind x).realizes_snd F) (r.event_ge 1)
  rw [r.cut_ge, ge_ind, ite_eq_right (by norm_num), ite_eq_left le_rfl] at h
  exact h

/-- Pairing against an indicator is given by layer integration,
with integrability equivalent in the two descriptions. -/
public theorem pair_indicator_layer (x : L) (F : Score L) :
    let k t := rk (x ⊓ F.ge t) - (if t ≤ 0 then rk x else 0)
    (Integrable (fun p => p.1 * p.2) ((ind x).pairLaw F) ↔ Integrable k) ∧
      (Integrable k → (ind x).pair F = ∫ t, k t) := by
  intro k
  have hi : Integrable k →
      Integrable (fun p => p.1 * p.2) ((ind x).pairLaw F) := by
    intro h
    apply via_cut
    change (F.slice (bot_le (a := x))).L1
    rw [l1_iff_integrable_rdist]
    refine h.abs.congr (.of_forall fun t => ?_)
    change |rk _ - _| = rdist ((F.slice _).ge t) (if t ≤ 0 then ⊤ else ⊥)
    rw [ge_slice, inf_comm x]
    split
    · rw [rdist_of_le le_top, RankIcc.rk_cut, RankIcc.rk_eq,
        abs_of_nonpos (sub_nonpos.mpr (rk_mono inf_le_right))]
      simp
    · rw [rdist_comm, rdist_of_le bot_le, RankIcc.rk_cut]
      simp [abs_of_nonneg (rk_nonneg _)]
  have eq : (ind x).pairLayer F = k := by ext; simp [pairLayer, k]
  have hf : (ind x).L1 := (bounded_ind x).l2.l1
  have fw := pair_by_layer (G := F) hf
  rw [eq] at fw
  exact ⟨⟨fun h => (fw h).1, hi⟩, fun h => (fw (hi h)).2⟩

end OAI.NumberTheory.Langlands.Score

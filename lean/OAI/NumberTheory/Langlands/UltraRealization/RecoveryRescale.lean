module

public import OAI.NumberTheory.Langlands.Rescale
public import OAI.NumberTheory.Langlands.UltraRealization.Recovery

/-!
# Changing distance units at the stages of a realization
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.UltraRealization

open Geometry.Langlands

open Filter

variable {ι : Type*} {U : UFrame ι} {X : Type*} {Y : ι → Type*}
  [PseudoMetricSpace X] [∀ i, MetricSpace (Y i)]
  (R : UltraRealization U X Y) (c : ι → PosReal)

noncomputable def stagesRescale :
    UltraRealization U X (fun i => Rescaled (c i) (Y i)) where
  scale i := R.scale i / c i
  rep x i := ⟨R.rep x i⟩
  pos i := div_pos (R.pos i) (c i).property
  tendsto_dist x y := (R.tendsto_dist x y).congr (fun i => by
    rw [Rescaled.dist_eq, ← mul_assoc, div_mul_cancel₀ _ (c i).property.ne'])

variable {R}

lemma realizes_stagesRescale_iff {x} {u} :
    (R.stagesRescale c).Realizes u x ↔ R.Realizes (fun i => (u i).val) x := by
  unfold Realizes
  have eq (i) : (R.stagesRescale c).scale i *
      dist (u i) ((R.stagesRescale c).rep x i) =
      R.scale i * dist (u i).val (R.rep x i) := by
    simp only [Rescaled.dist_eq, stagesRescale]
    rw [← mul_assoc, div_mul_cancel₀ _ (c i).property.ne']
  rw [funext eq]

variable [∀ i, CAT0 (Y i)] [∀ i, CompleteSpace (Y i)]

theorem Recovers.stagesRescale {f g d} (h : R.Recovers f g d) :
    (R.stagesRescale c).Recovers f (fun i => (g i).rescale (c i)) d where
  M x _ ht := (h.M x ht).congr (fun i => by
    simp only [Concave.M_rescale, UltraRealization.stagesRescale]
    rw [← mul_assoc, div_pow, div_mul_cancel₀ _ (pow_pos (c i).property _).ne'])
  prox x _ ht := by
    simp only [realizes_stagesRescale_iff, Concave.prox_rescale _ _ ht]
    exact h.prox x ht

theorem RecoversPair.stagesRescale {D E dh dv} (h : R.RecoversPair D E dh dv) :
    (R.stagesRescale c).RecoversPair D (fun i => (E i).rescale (c i)) dh dv where
  h := h.h.stagesRescale c
  v := h.v.stagesRescale c
  mix ha hb := by
    simp only [DegreePair.mix_rescale]
    exact (h.mix ha hb).stagesRescale c

end OAI.NumberTheory.Langlands.UltraRealization

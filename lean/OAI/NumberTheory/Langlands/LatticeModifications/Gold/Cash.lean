module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Chord

/-! # Clip budget -/

@[expose] public section

noncomputable section
open Filter Set Topology

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

variable {Λ : Type*} [Lattice Λ] [Ranked Λ] [BT Λ]

lemma gap_le_after_clip {M P L : Λ} (hp : P ≤ M) (hl : L ≤ M) {σ : ℝ} (hσ : 0 ≤ σ) :
    gap P L ≤ gap (shift P (-σ)) L + gap M (L ⊔ shift M (-σ)) := by
  have eq (X : Λ) :
      gap X L - gap (shift X (-σ)) L = gap (X ⊓ shift L σ) L := by
    rw [gap_shift_left, neg_neg]
    unfold gap
    rw [inf_assoc, inf_eq_right.mpr (le_shift L hσ)]
    ring
  have low := gap_mono_left (inf_le_inf hp (le_refl (shift L σ))) L
  rw [← eq, ← eq] at low
  rw [← sub_le_iff_le_add']
  refine low.trans_eq ?_
  have hm := shift_le M (neg_nonpos.mpr hσ)
  rw [gap_eq, gap_eq, gap_eq,
    sup_eq_left.mpr hl, sup_eq_left.mpr (sup_le hl hm), sup_comm _ L]
  ring

end OAI.NumberTheory.Langlands.LatticeModifications.Gold

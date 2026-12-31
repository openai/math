module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cassette
public import OAI.NumberTheory.Langlands.LatticeModifications.Stays
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lighting
import OAI.NumberTheory.Langlands.LatticeModifications.SlotMult
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.MultNatural
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Respool

/-! Neutrality is stable under whiskering a bounded-rank packet on disjoint slots. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.Neutral

open Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {a b c : Batch M.N} {s : Station I}
  {p : Lamps M} {f : Tape M a b} {X Y : Finset ℕ}

lemma wr_disjoint (h : f.Neutral s p) (good : ∀ i, (p i).Good)
    (solo : M.SoloSlot s.U) (d : Disjoint X Y)
    (aX : a.Stays s.U X) (bX : b.Stays s.U X) (cY : c.Stays s.U Y)
    (bd : ∃ k, ∀ᶠ i in s.U.f, (M.bench i).rank (M.value c i) ≤ k) :
    (f.wr c).Neutral s p := by
  obtain ⟨k, hk⟩ := bd
  rw [neutral_damage] at h ⊢
  have hh := h.mul_const k
  rw [zero_mul] at hh
  refine squeeze_zero' (.of_forall fun i => (p i).damage_nonneg _) ?_ hh
  filter_upwards [solo.mult d aX cY, solo.mult d bX cY, hk] with i x y z
  change (p i).damage (M.fire i ((f.val i).wr (c i))) ≤ _
  rw [← (good i).damage_iso_seq ((M.bench i).F.map_isIso x)]
  rw [← M.mult_wr, (good i).damage_seq_iso _ ((M.bench i).F.map_isIso y), (good i).damage_wr]
  exact mul_le_mul_of_nonneg_left z ((p i).damage_nonneg _)

lemma wl_disjoint (h : f.Neutral s p) (good : ∀ i, (p i).Good)
    (solo : M.SoloSlot s.U) (d : Disjoint X Y)
    (aX : a.Stays s.U X) (bX : b.Stays s.U X) (cY : c.Stays s.U Y)
    (bd : ∃ k, ∀ᶠ i in s.U.f, (M.bench i).rank (M.value c i) ≤ k) :
    (f.wl c).Neutral s p := by
  obtain ⟨k, hk⟩ := bd
  rw [neutral_damage] at h ⊢
  have hh := h.mul_const k
  rw [zero_mul] at hh
  refine squeeze_zero' (.of_forall fun i => (p i).damage_nonneg _) ?_ hh
  filter_upwards [solo.mult d.symm cY aX, solo.mult d.symm cY bX, hk] with i x y z
  change (p i).damage (M.fire i ((f.val i).wl (c i))) ≤ _
  rw [← (good i).damage_iso_seq ((M.bench i).F.map_isIso x)]
  rw [← M.mult_wl, (good i).damage_seq_iso _ ((M.bench i).F.map_isIso y), (good i).damage_wl]
  exact mul_le_mul_of_nonneg_left z ((p i).damage_nonneg _)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.Neutral

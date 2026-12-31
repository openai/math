module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Wired
public import OAI.NumberTheory.Langlands.FundamentalCurve.ForkMore
public import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic

/-!
# Ranks under compression and forks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac Classical
open Shadow

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
  {P : Pool W.Live} {M : Type} {m : M → Model k P}

open Mor

variable [W.Laws] {X Y : W.C}

theorem Corner.rank_i (c : Corner X Y) : W.score.rank c.i = W.size Y := by
  refine le_antisymm (W.rank_le_src _) ?_
  simpa only [c.ip, W.rank_aid] using W.seq.rank_left c.i c.p

theorem Corner.rank_p (c : Corner X Y) : W.score.rank c.p = W.size Y := by
  refine le_antisymm (W.rank_le_tgt _) ?_
  simpa only [c.ip, W.rank_aid] using W.seq.rank_right c.i c.p

theorem Corner.rank_e (c : Corner X Y) : W.score.rank c.e = W.size Y := by
  refine le_antisymm ((W.seq.rank_left _ _).trans_eq c.rank_p) ?_
  simpa only [c.e_p, c.rank_p] using W.seq.rank_left c.e c.p

theorem Corner.rank_read_le (c : Corner X Y) (f : Mor X X) :
    W.score.rank (c.read f) ≤ W.score.rank f :=
  (W.seq.rank_right _ _).trans (W.seq.rank_left _ _)

theorem Fork.size (b : Fork X) : W.size b.K + W.size b.Q = W.size X :=
  (W.size_bip _ _).symm.trans (W.size_iso b.iso).symm

theorem Fork.IsKernel.rank {b : Fork X} {f : Mor X X} (h : b.IsKernel f) :
    W.score.rank f = W.size b.Q := by
  rw [← b.quot.rank_e]
  apply le_antisymm
  · simpa only [h.quot] using W.seq.rank_left b.quot.e f
  · obtain ⟨u, hu⟩ := h.split
    rw [← hu]
    exact W.seq.rank_left _ _

theorem Fork.rank_le (b : Fork X) (split : W.KerSplit)
    {f : Mor X X} (h : b.ker.IsSub f) (hr : W.score.rat (b.ker.read f)) :
    W.score.rank (b.ker.read f) + W.score.rank (b.quot.read f) ≤ W.score.rank f := by
  obtain ⟨T, c, hT, hc, _⟩ := split _ hr
  have hi : ∃ u, (b.pad T).ker.read (f ▷ₐ T) ≫ₐ u ≫ₐ (b.pad T).ker.read (f ▷ₐ T) =
      (b.pad T).ker.read (f ▷ₐ T) := by
    simp only [Corner.pad_read_left]
    exact hc.inner
  obtain ⟨v, w, h⟩ := (b.pad T).diagonal_factors (h.pad T) hi
  have e := (W.seq.rank_right v _).trans (W.seq.rank_left (f ▷ₐ T) w)
  rw [← h, W.rank_map, pad_ker, pad_quot, Corner.pad_read_left, Corner.pad_read_left,
    (W.whisker T hT).rank, (W.whisker T hT).rank, (W.whisker T hT).rank, ← add_mul] at e
  exact le_of_mul_le_mul_right e hT

theorem Corner.rank_full (c : Corner X Y) {f : Mor X X}
    (h : c.IsSub f ∨ c.IsQuot f) (hf : W.score.rank f = W.size X) :
    W.score.rank (c.read f) = W.size Y := by
  obtain ⟨i, rfl⟩ := W.rank_full hf hf
  apply le_antisymm (W.rank_le_src _)
  rcases h with h|h
  · have e : c.read i.hom ≫ₐ c.i ≫ₐ i.inv = c.i := by
      rw [← seq_assoc, ← h.eq, seq_assoc, i.hom_inv, seq_aid]
    rw [← c.rank_i, ← e]
    exact W.seq.rank_left _ _
  · have e : (i.inv ≫ₐ c.p) ≫ₐ c.read i.hom = c.p := by
      rw [seq_assoc, ← h.eq, i.inv_hom_seq]
    rw [← c.rank_p, ← e]
    exact W.seq.rank_right _ _

module

public import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.ScoreSpace

/-!
# Supermodularity of pairing
-/

public section

namespace OAI.NumberTheory.Langlands.Score

open MeasureTheory

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] {F G H : Score L}

theorem pair_ind_super (hf : F.L1) (x y : L) :
    F.pair (.ind x) + F.pair (.ind y) ≤ F.pair (.ind (x ⊔ y)) + F.pair (.ind (x ⊓ y)) := by
  obtain ⟨a,ha⟩ := pair_ind_by_layer hf x
  obtain ⟨b,hb⟩ := pair_ind_by_layer hf y
  obtain ⟨c,hc⟩ := pair_ind_by_layer hf (x ⊔ y)
  obtain ⟨d,hd⟩ := pair_ind_by_layer hf (x ⊓ y)
  rw [ha,hb,hc,hd, ← integral_add a b, ← integral_add c d]
  refine integral_mono (a.add b) (c.add d) (fun t => ?_)
  have h := gap_sup_add_gap_inf x y (F.ge t) (F.ge t)
  rw [sup_idem, inf_idem] at h
  unfold gap at h
  dsimp
  split <;> linarith [rk_sup_add_rk_inf x y]

theorem pair_super (hf : F.L2) (hg : G.L2) (hh : H.L2) :
    F.pair G + F.pair H ≤ F.pair (G ⊔ H) + F.pair (G ⊓ H) := by
  obtain ⟨a,ha⟩ := hf.pair_by_layer hg
  obtain ⟨b,hb⟩ := hf.pair_by_layer hh
  obtain ⟨c,hc⟩ := hf.pair_by_layer (hg.sup hh)
  obtain ⟨d,hd⟩ := hf.pair_by_layer (hg.inf hh)
  rw [ha,hb,hc,hd, ← integral_add a b, ← integral_add c d]
  refine integral_mono (a.add b) (c.add d) (fun t => ?_)
  simp only [pairLayer, ge_sup, ge_inf]
  linarith [pair_ind_super hf.l1 (G.ge t) (H.ge t)]

end OAI.NumberTheory.Langlands.Score

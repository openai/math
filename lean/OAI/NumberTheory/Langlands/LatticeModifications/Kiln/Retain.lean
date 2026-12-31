module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Defrost

/-!
# Latching a signed summand
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln

open Supply Vacuum Dust
open Filter Topology
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
variable (G : Palet N C) (w : Weave N Badge)

def kept (c : Cell Badge) : G.Cut (w.term c.A c.G) :=
  G.map (w.retain c) ⊤

lemma kept_bill {F} (ok : w.Cycles F) {c} (fit : c.Fits F) :
    bill G w.toMill c (kept G w c) ≤ G.rank (w.cell c).col - G.rank (w.v c) := by
  let I := G.map (w.inc c) ⊤
  have k : I ≤ G.latch (w.cell c).d (tip w.toMill c) (kept G w c) := by
    refine le_inf ((G.map_le _).mp ?_) ((G.map_le _).mp ?_)
    · unfold I; rw [← G.map_seq]
      exact le_rfl
    · unfold I; rw [← G.map_seq, ok.complex fit]; exact Palet.leads_zero
  have b := G.map_size_le (w.retract c) (G.map (w.inc c) ⊤)
  rw [← G.map_seq, ok.split fit, G.map_aid, G.size_top] at b
  rw [bill, Palet.slack, G.shortfall_le, G.size_top, mul_sub]
  exact sub_le_sub le_rfl (b.trans (G.size_mono k))

lemma gate_loss [RotorKit.{0,0}] (h : G.Market) (X) (c)
    {v : Spigot (w.v c)} (hv : v.Rotor G.rank) :
    G.counter.loss (w.gate X c v) ≤
      G.waste (w.b.mul X c.A (X ∪ c.A)) (kept G w c) :=
  h.loss_one _ _ hv

end OAI.NumberTheory.Langlands.LatticeModifications.Kiln

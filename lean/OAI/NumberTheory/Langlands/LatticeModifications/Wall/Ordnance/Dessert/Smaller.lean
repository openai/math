module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Ensemble

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance.Dessert

open _root_.CategoryTheory AG Space Mint

variable {R : Roster} {S T : Shape R}

open WT Ensemble Lab

variable {A : Ordnance S} {σ : Type} [Finite σ] {d : Dial S σ}
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k] [ReelBase R] [ReelLegend R]
    {a j : ℕ} {i : R.I} {ι : Type}
    {l : ℕ} (hi : A.floor ≤ l) {q q' : Years S a l}
    {e : ι → (S.profile i).Aux → ℕ} {x : ι → Input S i a} {D : Finset ι}
    (le : q ≤ q')

variable [WK.StackAPI R.k] [BMLaws (Space R.k)] [CycleAPI R.k] [ChargeAPI R.k] [EAPI R.k]
    [ReelLegible R]

/-- Use on recipe supplied by Subpacket Cover. The witness after support enlargement. -/
theorem smaller (Y : Node R.k) (f : (q.2.1.node i Unit).Map Y)
    (z : Y.E) (ag : f.pull z = combined e x D q)
    (y : Y.K) (ch : EO.part j (EO.charge y) = EO.part j z)
    {c} (r : (daily A d i (actual hi q')).Recipe j (combined e x D q') c)
    (m : (r.frame.backedBy (((reelAt S i a l).step le).trans f)).Matches r.script j y) :
    Witness r ((((reelAt S i a l).step le).trans f).kPull y) := by
  refine ⟨m.of_backedBy, ?_⟩
  let g : (q'.2.1.node i Unit).Map (q.2.1.node i Unit) := (reelAt S i a l).step le
  change EO.part j (EO.charge ((g.trans f).kPull y)) = EO.part j (combined e x D q')
  rw [← Node.Map.pull_charge, ← Node.Map.pull_part, ch,
    Node.Map.pull_part, Node.Map.pull_trans, ag, combined, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => q.2.1.legend_step q'.2.1 le ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert

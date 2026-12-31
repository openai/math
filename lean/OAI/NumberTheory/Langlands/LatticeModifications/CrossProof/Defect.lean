module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Universal
public import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Fold

/-! # Universal defect estimate for the folded exchange -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
open AG Space chain Corr.Recipe Op

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] (x y : Step n E)

local notation "hr" => width x y true

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChainOrientation p k n E]

namespace Fold
variable {p k x y} (z : Fold p k x y) (t : Bool)

variable [CarrierAPI k] [CycleAPI k] [FlatAPI k] [EulerAPI k] [DescentAPI k]

lemma gap_slice : z.result.UGap (slice p k x y false) := by
  have ua : SingleAway p (enter p k x y false) (inc p k x y false) := by
    intro K _ _ _ _ a ha
    obtain ⟨b, e, _, u⟩ := outside z.rank false K a ha
    exact ⟨b, e, u⟩
  refine universal ua z.fstProp center_closed.carries.proper
    (inferInstanceAs (Mono (inc p k x y false))) (wing_pb ..)
    z.turn.2.2 z.turn.1 (slice_degree _ _ _ _ _ z.rank) ?_ (Nat.succ_pos hr)
    ((z.sub false).strong (Nat.succ_pos _))
    (proj_shift (z.sub false).law (-chern (outerLine p k x y false) 1))
  rw [z.post, map_sub, map_neg, z.out_eq, z.sub_eq, ← sub_eq_add_neg, neg_sub]

lemma gap :
    z.result.UGap (eulerOn (pair.blot p k x y y.down)
      (pair.blot p k x y y.down).zeroSet) := by
  have c := wing_carries p k x y false
  rw [show y.down = fromSide y false by unfold fromSide; cases y.down <;> rfl,
    ← eulerAt_map (pair.bottle_rank _ _ _ _ _ z.rank) _ c (Set.Subset.refl _)]
  exact ugap_post z.gap_slice (locus.proper c.closed) c.bequiv _

end Fold
end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof

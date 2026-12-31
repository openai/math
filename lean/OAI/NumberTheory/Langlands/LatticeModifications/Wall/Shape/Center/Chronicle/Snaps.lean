module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade.Splice.Snap
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Chronicle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Tells.Beacon
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Trait.ClipTag

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Collect
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Tells.Decklight
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lid

/-!
# Splicing the bare coupon
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

variable {R : Roster} {S : Shape R} {c : S.Center} {A : Ordnance S} {n : ℕ+}

lemma Chronicle.splice (k : c.Chronicle) (ep : A.Epoch) (fine : A.T.Fine n)
    (high : ∀ i m, A.N i = some m → n ≤ m)
    (tells : ∀ h, (k.latch A.T n h).Tells) :
    k.market.Splice A () n c := by
  intro F C t act
  obtain ⟨v⟩ := act.lid fine high c.peg
  refine ⟨_, _, v.tag, v.fold, fun _ _ _ h => v.near_fold h, ?_⟩
  rintro U X e ⟨l, p⟩ x d
  obtain ⟨a, rfl, e⟩ := v.rec_fold x
  rw [← e]
  exact p.read_at ep.body act _ _ (ep.cal act _) a
    ((tells l).peg_read _ _ _ t act.nonzero v.hat) (v.snap a) (v.pilot a) d

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

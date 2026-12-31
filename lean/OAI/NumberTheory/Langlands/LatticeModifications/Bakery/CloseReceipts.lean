module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Receipts
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TapeSea
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SingletonMix
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CalmPositive
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-!
# Receipt-independence from tightness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bakery

open PIT Supply

theorem receipts : Receipts := by
  constructor
  · intro I s M p b x A m h q r a
    have u := a.credit h.allowed q
    exact (b.toFoundation.vacant u.allowed
      ((Approaches.const s.F.supports_zero).congr (u.zero.mono fun _ t => t.symm))
      u.mint).mark
        (a.root b.toAdjusted h q).1.toMark (a.fits h) a.join
  · intro I s M p b x A m h q r t e d P sq
    simpa only [put_penny,Bench.Eye.map_aid,Mor.aid_push] using
      (b.tight sq).put b.full h h q q (.of_forall fun _ => by rw [deg_empty,add_zero])
        M.penny e d

end OAI.NumberTheory.Langlands.LatticeModifications.Bakery

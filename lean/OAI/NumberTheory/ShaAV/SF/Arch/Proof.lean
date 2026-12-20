module

public import OAI.NumberTheory.ShaAV.SF.Arch.Interface
import OAI.NumberTheory.ShaAV.SF.Arch.Seed
import OAI.NumberTheory.ShaAV.SF.Arch.FoilMove
import OAI.NumberTheory.ShaAV.SF.Arch.Descent
import OAI.NumberTheory.ShaAV.SF.Arch.Charge

/- Modified from ShaFiniteness.Arch.Proof; see also credits in ShaFiniteness. -/


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Jets Arch

public instance archTheoryV [FlagTheory.{1}] : ArchTheoryV where
  prepare {u D S} t _ m J {s} W {M} l N _ hm hN := by
    let j := dyLen D.n (seedScaleV u s)
    have hj : Sized D.n j (seedScaleV u s) := dyLen_spec D.large (by money only [W.pos])
    have hB : SmallPort (HCoordV u (seedGridV u) j) D.n :=
      (SmallPort.gridV u D.large (seedGrid_dyadicV u)).prod (hj.smallPadV _)
    obtain ⟨q,ho⟩ := D.room.fresh
      ((pool_smallV _ _ _ D.large W.pos).prod (u.k_sized D.large W.pos).small) hB W.port
    obtain ⟨c⟩ : Nonempty (Canvas t (cellsV u) (widthV u s)) :=
      Canvas.nonempty _ (by money only [W.pos]) (NeZero.pos _)
    obtain ⟨Y,hs,hy⟩ := c.enlargeV hm J l W.pos hj q
    exact ⟨Y, descentV (chargeV t J W l) hm
      (c.seedV hm J W l hy q ho hs)
      (Canvas.start_roundV hm W l q ho hs hB)
      (c.comparator_foilV hm J l W hy) hN⟩

end OAI.NumberTheory.ShaFiniteness

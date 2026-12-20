module

public import OAI.NumberTheory.ShaFiniteness.Arch.Interface
import OAI.NumberTheory.ShaFiniteness.Arch.Seed
import OAI.NumberTheory.ShaFiniteness.Arch.FoilMove
import OAI.NumberTheory.ShaFiniteness.Arch.Descent
import OAI.NumberTheory.ShaFiniteness.Arch.Charge

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Jets Arch

public theorem archTheory [FlagTheory.{1}] : ArchTheory where
  prepare {E u D S} t _ m J {s} W {M} l N _ hm hN := by
    let j := dyLen D.n (seedScale u s)
    have hj : Sized D.n j (seedScale u s) := dyLen_spec D.large (by money only [W.pos])
    have hB : SmallPort (HCoord (seedGrid u) j) D.n :=
      (SmallPort.grid D.large (seedGrid_dyadic u)).prod hj.small
    obtain ⟨q,ho⟩ := D.room.fresh
      ((pool_small _ _ _ D.large W.pos).prod (u.k_sized D.large W.pos).small) hB W.port
    obtain ⟨c⟩ : Nonempty (Canvas t (cells u) (width u s)) :=
      Canvas.nonempty _ (by money only [W.pos]) (NeZero.pos _)
    obtain ⟨Y,hs,hy⟩ := c.enlarge hm J l W.pos hj q
    exact ⟨Y, descent (charge t J W l) hm
      (c.seed hm J W l hy q ho hs)
      (Canvas.start_round hm W l q ho hs hB)
      (c.comparator_foil hm J l W hy) hN⟩

end OAI.NumberTheory.ShaFiniteness

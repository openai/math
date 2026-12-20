module

public import OAI.NumberTheory.ShaFiniteness.Initial.ShowTheory
import OAI.NumberTheory.ShaFiniteness.Initial.Fuse.Core
import OAI.NumberTheory.ShaFiniteness.Initial.Area.Dense
import OAI.NumberTheory.RankCircuits.Analytic.Zeta.PNT

/-! Establishing the dense system of the initial square; discharges `ShowTheory`.
See guides in `Initial.Fuse.Core` and `Initial.Area.Dense`. -/

public section

namespace OAI.NumberTheory.ShaFiniteness

instance [TapeTheory] : ShowTheory where
  dense h := Area.dense OAI.NumberTheory.RankCircuits.Zeta.basic h h.core

end OAI.NumberTheory.ShaFiniteness

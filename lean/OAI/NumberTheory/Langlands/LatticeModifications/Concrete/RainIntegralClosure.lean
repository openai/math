module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RainIntegralSpindle
public import OAI.NumberTheory.Langlands.SpiralConcrete
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedEarlyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Smooth

/-!
# Rain closure
-/

public section

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Concrete

open AG ArithmeticShtukas
open scoped AG.Concrete LatticeModifications.Concrete

theorem crc [HaveLocale] [Threaded] : Rain.CRC := by
  constructor
  · intro F _ _ p S l w a
    exact a.imprint_one _ _
  · intro F _ _ p S l
    exact fun _ hw => MarkCH.echo_std _ (l.setting Unit).wtRep_diag_lc hw

end LatticeModifications.Concrete

end OAI.NumberTheory.Langlands

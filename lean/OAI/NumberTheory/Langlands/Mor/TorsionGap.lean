module

public import OAI.NumberTheory.Langlands.Mor.GapAdj
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Gap adjunction on torsion
-/

public section
namespace OAI.NumberTheory.Langlands.Mor

open ArithmeticIntersections Arith
open scoped Ac

theorem gapT {R : Arith} {X Y : R.C} [IsTorsion X] [IsTorsion Y] (f : Mor X Y) :
    f.GapAdj := by
  intro u v
  rw [gap, gap, rk_sb, rk_sb, rk_sb, rk_sb, ← deg_proj_push,
    ← seq_push, deg_push, ker_seq, Sb.ker_proj]

end OAI.NumberTheory.Langlands.Mor

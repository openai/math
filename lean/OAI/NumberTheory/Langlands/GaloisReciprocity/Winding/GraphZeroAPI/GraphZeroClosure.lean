module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.GraphZero
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Braid
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.LMS.JClosure

/-!
# Closure for GraphZeroAPI
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Arith EN

theorem GraphZeroAPI.proved : GraphZeroAPI where
  ticks_graph_zero G L s _ _ P D E a q hq X _ u t := by
    let := LMS.jTheory.{0}
    obtain ⟨w,hw⟩ := braid_cylinder G D E a X u t
    refine (congrArg₂ (s.ticks _) (braid_zero G D E a L P X q hq).symm hw).trans ?_
    rw [LMS.Solar.ticks,← Row.indicator,
      Row.indicator_act,Row.indicator_left,s.laws.J_act,s.laws.J_mul,
      s.laws.J_zero_left,s.laws.J_zero_right,(P.centered q).rk_eq]
    simp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

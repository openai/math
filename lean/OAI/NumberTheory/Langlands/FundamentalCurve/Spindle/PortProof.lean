module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.PortAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersectionsResolutionLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Unique
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Console.Ship
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Slice
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Jack

/-!
# Horizontal ports
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open ArithmeticIntersections Arith


theorem portAPI_core [ResolutionAPI false] [RegularResolutionAPI]
    [BasedTestAPI] [BasedLiftAPI false] [BasedUniqueAPI] : PortAPI where
  realize := by
    intro I U _ R T L _ _ s l G _ D w v
    have g : (res D).Good false := w.reg.horiz_good false (by simp)
    have h : D.ScalesDegree := by
      intro z X p e
      rw [D.eval_of_mem z e]
      exact w.scales z ⟨p,e⟩
    let c : Console U D := ⟨w,g,h.translate g.toValid,v,T,L,s,l⟩
    exact ⟨c.law,c.idleLaw,c.dockLaw,c.house,c.house_valid⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

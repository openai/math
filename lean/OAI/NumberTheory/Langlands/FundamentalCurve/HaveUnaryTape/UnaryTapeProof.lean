module

public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryTape
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetFullAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.UnaryConst

/-! Unary tape operations land on unary wires. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem HaveUnaryTape.make [LevelSourceAPI] [KernelAPI] [Arith.HaveTiltTrick]
    [Jet.GenericAPI] [JetLevelAPI] :
    HaveUnaryTape where
  onWires := by
    intros B _ _ T _ _ L r t l hl
    have core {X} (x : L.unary.pred X) :=
      (L.mem_iff_core (L.D.sub.incl x)).mp x.property
    have clear (w : NNReal) {X} (x : L.unary.pred X) :=
      hl.source_good.sectionLaws.clear_sections w.property (core x)
    have inc (w : NNReal) {X} (x : L.unary.pred X) :
        L.D.sub.incl (hl.sections w x) =
          (Jet.jetSource l).sections L.sample w (B.R.ofN X) (L.D.sub.incl x) :=
      L.incl_takeCut ((L.mem_iff_core _).mpr
        (L.sample_action.core_clear (B.R.neutral_ofN _) (clear w x)))
    exact {
      incl_kernel w f := L.incl_takeCut (hl.mem_kernel w.property f)
      incl_jet hf _ x := L.incl_takeCut ((L.mem_iff_core _).mpr
        (hl.jetSetup.genericLaws.tape (core x) hf))
      incl_sections := inc
      sections_const w _ x := by
        rw [L.const_iff, inc]
        exact clear w x
    }

end OAI.NumberTheory.Langlands.FundamentalCurve

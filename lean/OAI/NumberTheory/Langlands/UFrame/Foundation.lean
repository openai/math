module

public import OAI.NumberTheory.Langlands.SpoolDiagonal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.FormalN
public import OAI.NumberTheory.Langlands.Low.Gear
public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.ArithmeticGeometry.Langlands.WindowDescentAPI.WindowDescent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowWitness
import OAI.NumberTheory.Langlands.UFrame.SpoolAttained

/-! Spooling neutral bundles at one place. -/

public section
namespace OAI.NumberTheory.Langlands.UFrame

open ArithmeticGeometry.Langlands

open ArithmeticIntersections Arith

theorem formal_port_attained [WindowDescentAPI]
    {I : Type} (U : UFrame I) [Serre.Available.{0}] [LocalLimitsKit.{0,0}]
    {B : Base} [B.Valid] [SlopeTensor B.R] [NeutralTensor B.R]
    (v : B.R.Place) [v.Central] (e : Eval v.Tors)
    [Subsingleton (Eval (U.evalLimit e))] [LengthComplete (U.evalLimit e)]
    {d} (hd : 0 < d) :
    (Low.port (U.lowSpool e (SpoolData.length _) v.formalN (v.evlen_formalN e)) hd).sys.Attained := by
  apply lowSpool_port_attained
  intro X Y hy
  exact Place.windowWitness (WindowDescentAPI.descends B) (v := v) e hd
    (B.R.nIncl X) (B.R.nIncl Y) Y.2 hy

end OAI.NumberTheory.Langlands.UFrame

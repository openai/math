module

public import OAI.NumberTheory.Langlands.SpoolDiagonal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.FormalN
public import OAI.NumberTheory.Langlands.Low.Road
public import OAI.NumberTheory.Langlands.Active.Rote
public import OAI.NumberTheory.Langlands.Valid

/-! # Rote on passive-port windows
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ocarina

open CategoryTheory.Langlands

open ArithmeticIntersections Arith

class WindowLaw : Prop where
  passive
      [Serre.Available.{0}] [LocalLimitsKit.{0,0}]
      {B : Base} [B.Valid] [SlopeTensor B.R] [NeutralTensor B.R]
      (v : B.R.Place) [v.Central] (e : v.Eval) {I : Type} (U : UFrame I)
      [Subsingleton (Eval (U.evalLimit e.asLocal))]
      {d} (hd : 0 < d) :
      (Low.port
        (U.lowSpool e.asLocal (SpoolData.length _) v.formalN (v.evlen_formalN e.asLocal))
        hd).active.Rote (U.spoolDiagonal _)
  rote
      {K C N : Ac.{0}} [Tensor K] [Abel K] [Measured K] [Tensor N]
      [Abel C] [Measured C] [TauDepth C] [LocalCore C]
      [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
      {I : Type} {U : UFrame I} {s : SpoolData K}
      {G : TFun (U.spool fun _ => s) (FB C)}
      {S : Store.{0}} {D : ChartBook S}
      {P : PackOn D N} {J : TFun N K}
      [Wires.ExtensionKit.{0,0}]
      (g : Low.Deployment U s G P J)
      {d} (hd : 0 < d)
      (h : (Low.port G hd).active.Rote (U.spoolDiagonal _)) :
      (g.L.B.R.port hd).active.Rote g.L.enter

end OAI.NumberTheory.Langlands.LatticeModifications.Ocarina

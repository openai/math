module

public import OAI.NumberTheory.Langlands.ResolutionResolution
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Wires
public import OAI.NumberTheory.Langlands.WireSys.Sub

/-!
# Resolution on neutral wires

Applied especially to horizontal systems in Paper 2.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.Sub

open ArithmeticIntersections Arith

variable {R : Arith} [R.NeutralTensor]

/-- The tautological model in the ambient arithmetic. -/
@[instance_reducible] def arithModel (U : R.wires.Sub) : U.sys.ArithModel where
  R := R
  F := R.nInclT
  emb := U.incl

/-- Resolution by intervals of wires (plus completion if `close`). -/
abbrev horiz (U : R.wires.Sub) (close : Bool) : U.arithModel.Resolution :=
  U.arithModel.res close

theorem horiz_valid (U : R.wires.Sub) (close : Bool) [ResolutionAPI close]
    (h : close = true → R.FormComplete) :
    (U.horiz close).Valid close :=
  ResolutionAPI.valid _ h

end OAI.NumberTheory.Langlands.WireSys.Sub

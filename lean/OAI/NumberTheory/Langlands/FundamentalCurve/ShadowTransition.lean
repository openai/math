module

public import OAI.NumberTheory.Langlands.ShadowLevel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Compress
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid

/-! # Wire transitions -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac

namespace Tower

variable {B : Base} [B.R.NeutralTensor]

class WireTransition (T : Tower B) : Prop where
  wireRat_mono {L M : T.Level} (h : L ≤ M) {X Y : B.R.NG} {f : Mor X Y} :
    L.WireRat f → M.WireRat f
  wireStrict_mono {L M : T.Level} (h : L ≤ M) {X Y : B.R.NG} {f : Mor X Y} :
    L.WireStrict f → M.WireStrict f
  arrowTr_mono {L M : T.Level} (h : L ≤ M) {X Y : B.R.NG} {f : Mor X Y}
    (hf : L.WireRat f) (z : M.Z) :
    M.arrowTr z f = L.arrowTr (TimeGroup.map (Level.projOfLE h) z) f
  arrowTr_graph (L : T.Level) {X Y : B.R.NG} {f : Mor X Y} (hf : L.WireRat f) (z : L.Z) :
    (B.R.ng.map (L.arrowTr z f)).graph =
      L.D.eval z (X := bip (C := B.R.N) X Y) (B.R.ng.map f).graph
  arrowTr_ker (L : T.Level) {X Y : B.R.NG} {f : Mor X Y} (hf : L.WireRat f) (z : L.Z) :
    (B.R.ng.map (L.arrowTr z f)).ker =
      L.D.eval z (X := (show B.R.N from X)) (B.R.ng.map f).ker
  arrowTr_range (L : T.Level) {X Y : B.R.NG} {f : Mor X Y} (hf : L.WireRat f) (z : L.Z) :
    (B.R.ng.map (L.arrowTr z f)).range =
      L.D.eval z (X := (show B.R.N from Y)) (B.R.ng.map f).range

namespace Level

export WireTransition (wireRat_mono wireStrict_mono arrowTr_mono arrowTr_graph arrowTr_ker arrowTr_range)

end Level

end Tower

class HaveWireTransition : Prop where
  transition {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid]
    [SecondCountableTopology T.K] : T.WireTransition

attribute [instance] HaveWireTransition.transition


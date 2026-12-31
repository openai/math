module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Berth.Payload
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.CompactRead

/-!
Target laws of single compact window observations of score graph cuts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]

abbrev house (L : T.Level) (X : L.wires.C) : B.R.N := X

def panel (L : T.Level) {X Y : B.R.NG} (f : Mor X Y) :
    L.unary.pred (bip (L.house X) (L.house Y)) :=
  L.takeCut (B.R.ng.map f).graph

variable [RankQuotients.{0}]

def CompactPt.cabin {L : T.Level} (χ : L.CompactPt) (d : ℝ) :
    Berth.Cabin L.wires L.house (χ.read d).toRankPP where
  view f := (χ.read d).sp (L.panel f)
  age t X := (χ.read d).mark t (L.house X)

class Day (L : T.Level) : Prop where
  house_mass (X) : L.unary.mass (L.house X) = L.wires.size X
  panel_tr {X Y : B.R.NG} {f : Mor X Y} (hf : L.wires.rat f) (z : L.Z) :
    L.panel (L.wires.score.tr z f) = L.D.action.act z (L.panel f)
  panel_fn {X Y : B.R.NG} {f : Mor X Y} (hf : L.wires.rat f) :
    L.unary.IsFn (L.panel f)
  panel_ker {X Y : B.R.NG} {f : Mor X Y} (hf : L.wires.rat f) :
    L.D.sub.incl (L.unary.ker (L.panel f)) = (B.R.ng.map f).ker
  panel_ran {X Y : B.R.NG} {f : Mor X Y} (hf : L.wires.rat f) :
    L.D.sub.incl (L.unary.ran (L.panel f)) = (B.R.ng.map f).range
  reads (χ : L.CompactPt) {d} (hd : 0 ≤ d) : (χ.cabin d).Reads χ d
  braces (χ : L.CompactPt) (d : ℝ) {X Y}
      (p : (χ.read d).pred X) (q : L.unary.pred Y) :
    gap ((χ.read d).ten.cyl Y p) ((χ.read d).ten.lcyl X ((χ.read d).sp q)) =
      rk p * gap ⊤ q
  dimming (χ : L.CompactPt) {d} (hd : 0 ≤ d) {X Y : B.R.N}
      (f : Mor X Y) (p : L.unary.pred X) :
    d * rk (L.unary.map f (χ.residue p)) ≤
      rk ((χ.read d).map f ((χ.read d).sp p))

export Day (house_mass panel_tr panel_fn panel_ker panel_ran)

namespace CompactPt
export Day (reads braces dimming)
end CompactPt

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

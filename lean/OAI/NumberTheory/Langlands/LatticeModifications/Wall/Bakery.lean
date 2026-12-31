module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Harbor
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Season
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BrookeCurrent
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Rate

/-!
# Bake: seasons and readings

Main existence signature `BakeAPI`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open _root_.CategoryTheory AG Space Filter

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  {S : Shape R} {O : Layer S} {f : Fan S}

namespace Model.Hoist

variable {w : f.Wrap} {h : (1 : ℕ∞) ≤ O.level}
  {X : Model O 0} (a : X.Hoist (w.yachtModel O h))

abbrev yachtSkiff : X.farm.Skiff f.yachtLoad where
  base := X.map
  view := a.map ≫ w.yachtView O h

variable [ChartChow R.k] [Good (pt R.k)]

abbrev yachtCrop {D : Setting R} (r : Reading D O) (ν : D.Trace) : X.farm.Crop :=
  a.yachtSkiff.revenue (r.rate ν)

end Model.Hoist

variable [ChartChow R.k] [Good (pt R.k)]

namespace Fan.Wrap

structure Baked (w : f.Wrap) (d : f.Dial)
    (O : Layer S) (h : (1 : ℕ∞) ≤ O.level) : Prop where
  sail : (w.sailModel O h).Season S.sailDim
  yacht : (w.yachtModel O h).Season S.dim
  valid {X : Model O 0} {a : X.Hoist (w.yachtModel O h)}
      (ha : a.Noble) : a.yachtSkiff.Valid
  minted {X : Model O 0} {a : X.Hoist (w.yachtModel O h)}
      (ha : a.Noble) {D} (r : Reading D O) {ν} (hν : D.Balanced ν) :
    (a.yachtCrop r ν).Minted (S.dim + S.dim) a.yachtSkiff.current (r.rate ν)
  gross {X : Model O 0} {a : X.Hoist (w.yachtModel O h)}
      (ha : a.Noble) {D} (r : Reading D O) {ν} (hν : D.Balanced ν) (p g j) :
    (a.yachtCrop r ν).gross (EPicR.pull a.special.gdMap (w.billY O h p g j)) =
      ν 1 * d.V p g j

structure Bakery (w : f.Wrap) (d : f.Dial) : Prop where
  running : w.jib.Running f.yachtOp
  eventually_baked : ∀ᶠ n in atTop, ∀ ⦃O : Layer S⦄, O.Valid → n ≤ O.level →
    ∀ (h : (1 : ℕ∞) ≤ O.level), w.Baked d O h

end Fan.Wrap

class BakeAPI (S : Shape R) : Prop where
  exists_bakery (pos : ∀ i, 0 < S.panelDim i) (rk : S.RankOne) (f : Fan S) :
    ∃ (w : f.Wrap) (d : f.Dial), w.Bakery d

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

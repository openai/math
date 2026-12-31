module

public import OAI.NumberTheory.Langlands.AG.GD.Tile
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.PeakBody.PeakSkiff
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Jolt
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hrz
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Tithe
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BrookeCurrent
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.RootRate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Vent
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dome.TradesFull.TradeFull

/-!
# Samplers on peak models

Interface ("shop"). Conclusion `TradesFull` applies at high finite level on
a fixed season with resilient stage and geometry including calibration
of the current with the chosen crop.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space Ordnance Sampling

variable {R : Roster} {S : Shape R} {A : Ordnance S} {f : Fan S}
variable [Vent] [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Good (pt R.k)] [ChartChow R.k]

def Ordnance.PeakBody.Trading (X : A.PeakBody f) [NeZero X.O.level] : Prop :=
  X.P.Resilient A.N → X.farm.special.gd.Tiled → X.skiff.Valid →
  ∀ {C : X.farm.Crop} {μ wt},
    C.Minted (S.dim+S.dim) X.skiff.current μ → RootRate X.r wt μ →
    ∀ {F} {e : Season f F}, e.Active A.T A.N →
      X.dome.TradesFull (fun w => X.farm.special.hrz (-S.signed w)) e C wt

variable (S)

class Shop : Prop where
  high : ∃ n, ∀ {A : Ordnance S} {f} (X : A.PeakBody f) [NeZero X.O.level],
    n ≤ X.O.level → X.Trading

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Hinge.Low
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Rate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Bare
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.High

/-! The ordinary geometric ledger. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory MeasureTheory

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  {S : Shape R} {D : Setting R} {O : Layer S}

open Filter

namespace Ordnance

def belt (A : Ordnance S) (ν : A.D.Trace) : A.bunker.Ledger where
  crop (X : A.Rig) := X.M.skiff.revenue (X.r.rate ν)

structure Forge (A : Ordnance S) : Prop extends A.Hinge A.belt where
  high : 0 < A.floor
  skiff (X : A.Rig) : X.M.skiff.Valid
  minted {ν} : A.D.Balanced ν → ∀ (X : A.Rig),
    ((A.belt ν).crop X).Minted S.dim X.M.skiff.current (X.r.rate ν)

lemma Forge.nz {A : Ordnance S} (h : A.Forge) (X : A.Rig) : NeZero X.O.level :=
  ⟨(h.high.trans_le X.high).ne'⟩

end Ordnance

class Shape.HingeAPI (S : Shape R) : Prop where
  forge : S.RankOne → ∀ᶠ A in S.ordHigh, A.Forge

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt.Salinity
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Firm

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt

open AG Space Wall Brackish _root_.CategoryTheory

variable {R : Roster} {D : Setting R} {S : Shape R} {O : Layer S} [NeZero O.level]
  {σ : Type} {d : ℕ}

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [ChartChow R.k]

structure Spring (C : Coast D O σ d) : Prop where
  charted : Charted O.sp
  airy : O.spAct.gd.Airy
  firm : C.Y.Firm d
  stage : Cup.Stage O.spAct.gd C.s.gd (C.s.inc ≫ C.Y.special.map)
  dim : DimLE C.s.space (S.overhead O.level + d)
  wet : ∃! z : ECy C.s.space (S.overhead O.level + d), C.Y.Wet C.s z

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt

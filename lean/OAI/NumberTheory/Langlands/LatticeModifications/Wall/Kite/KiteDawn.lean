module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.KiteCargo
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cloak.Daylight

/-! # Daylight on kite cargo -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite
open _root_.CategoryTheory AG Space AG.Wing
variable {R : Roster} {S : Shape R} {l : ℕ} {T : Trait S}
  {ι : Type} {K : Kite S ι l} {n : ℕ+}

def Cargo.hinge (U : K.Cargo T n) : U.cloak.Hinge where
  C := U.C.space
  D := U.D.space
  c := U.C.map
  p := K.base.q.perfection R.p
  ds := K.base.ds.perfection R.p
  dq := K.base.dq.perfection R.p

variable (R)
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChartChow R.k] [AG.Good (pt R.k)]

class Dawn : Prop where
  rise {S : Shape R} {ι : Type} {l : ℕ} {K : Kite S ι l} {n : ℕ+} {T : Trait S}
    (h : K.Good T n) (le : Nat.card ι ≤ Nat.card (S.Full l)) (U : K.Cargo T n) :
    Nonempty (Cloak.Daylight U.hinge (Nat.card ι))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite

module
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Zeros

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite.Kite
public import OAI.NumberTheory.Langlands.AG.Wing.Stage

/-! # Feed from wing conservation and stage machinery -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space QC

open GD AG.Wing

namespace Kite

variable {R : Roster} {W : Shape R} {T : Trait W} {ι : Type}
variable {l m : ℕ} {n : ℕ+} {K : Kite W ι l}

/-- Geometry and approximation data for a kite. -/
structure Gear (K : Kite W ι l) (T : Trait W) (n : ℕ+) where
  good : K.Good T n
  lamp : K.F.Torch (air T l)
  wick : (W.costume l).Map (air T l) K.F.sp
  chain : (W.costumeMap l).arr ≫ wick.arr = (W.olive_equivariant l T).map.arr
  display : lamp.Show wick
  approx : display.Approximable
  smooth_s : ∃ d, SmoothModel R.p (K.base.S.perfection R.p) d
  smooth_q : ∃ d, SmoothModel R.p (K.base.Q.perfection R.p) d
  pqp : PerfectQP K.F.Y
  foot : K.F.Foot
  closed_s : ClosedImm K.F.rs
  closed_q : ClosedImm K.F.rq
  dense : Dense ((K.F.δ.pull K.F.π).zeroSetᶜ)
  dense_s : Dense ((K.F.stamp.sec.pull K.F.rs).zeroSetᶜ)
  dense_q : Dense ((K.F.b.pull K.F.rq).zeroSetᶜ)

class GearAPI (R : Roster) : Prop where
  gear {W : Shape R} {T : Trait W} {ι : Type} {l : ℕ} {n : ℕ+} {K : Kite W ι l} :
    K.Good T n → Nonempty (K.Gear T n)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite

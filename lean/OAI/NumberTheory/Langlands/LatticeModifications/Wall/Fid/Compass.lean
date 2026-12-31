module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BrookeCurrent

/-!
Witnesses for interpreting raw orientations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open AG Space _root_.CategoryTheory Shape

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

/-- Reading the matrix orientation in entry-digit coordinates. -/
def Dial (S : Shape R) (l : ℕ) [NeZero l] : Prop :=
  ∃ u : S.atlas l ⟶ R.meadow (S.Full l),
    OpenImm u ∧
    (∀ {A : R.Alg} (x : S.atlas l A) (b : S.Block) e i j (n : Fin l),
      (u.app x (⟨b,e,i,j⟩,n)) ^ R.p ^ (n:ℕ) =
      JetRing.coeff (Gauge.matrix (Matrices.block x b) e i j) n (by simp)) ∧
    S.atlasOp l = R.chartOp _ u

/-- Auxiliary conditions in the orientation recipe. -/
structure Compass (S : Shape R) : Prop where
  point : QP (pt R.k)
  finite (l : ℕ) : Finite (S.Full l)
  matrix (l : ℕ) [NeZero l] : PerfectQP (S.atlas l)
  dial (l : ℕ) [NeZero l] : Dial S l
  parameter : PerfectQP R.line
  parameter_dial : OpenImm (X := R.line) (Y := R.meadow Unit) ⟨fun x _ => x, fun _ _ => rfl⟩
  meadow (ι : Type) [Fintype ι] :
    BFlat (toPt (R.unitFlat ι)) (Fintype.card ι) ∧ BEquiv (R.meadowFlat ι) ∧
    (∀ {A : R.Alg} (v : R.meadow ι A),
      (R.meadowFlat ι).app v = ((), fun i => core.proj _ _ (v i)))
  good {X : Space R.k} : PerfectQP X → Good X
  product {X Y : Space R.k} : PerfectQP X → PerfectQP Y → PerfectQP (X ×ₛ Y)
  bflat {X Y : Space R.k} (f : X ⟶ Y) : OpenImm f → BFlat f 0
  chart {X Y : Space R.k} (f : X ⟶ Y) : PQPChart f → PerfectQP Y → BFlat f 0

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid

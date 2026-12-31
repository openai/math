module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Rate

/-!
# Frame-invariance of the calibrated multiplicity
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open AG Space _root_.CategoryTheory

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]

/-- On irreducible effective-point stages over either raw or residual layer,
the q of `OAI.NumberTheory.Langlands.LatticeModifications.Wall.Soundings` is constant (for a given
cycle). -/
structure Stable (S : Shape R) : Prop where
  raw {l : ℕ} [NeZero l] {X : Space R.k} {G : GD X}
    {f : X ⟶ S.atlas l} (stage : Cup.Stage (S.gd l) G f)
    (dim : DimLE X (S.overhead l)) (irred : IrreducibleSpace X.Pt)
    (c : ECy X (S.overhead l)) (x x' : X (baseAlg R.k)) :
    S.wingNumber f c x = S.wingNumber f c x'
  screen {O : Layer S} [NeZero O.level] (ho : O.Valid)
    {X : Space R.k} {G : GD X}
    {f : X ⟶ O.sp} (stage : Cup.Stage O.spAct.gd G f)
    (dim : DimLE X (S.overhead O.level)) (irred : IrreducibleSpace X.Pt)
    (c : ECy X (S.overhead O.level)) (x x' : X (baseAlg R.k)) :
    S.wingNumber (f ≫ O.spBase) c x = S.wingNumber (f ≫ O.spBase) c x'

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid


module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cloak
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BrookeCurrent
public import OAI.NumberTheory.Langlands.AG.DimensionRelative
public import OAI.NumberTheory.Langlands.AG.EulerAt

/-!
# Joint calibration on a pair of wing models
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cloak

open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {T : Trait S} {n : ℕ+} {l : ℕ}
    {M : Model (Layer.plain S l) T}

structure Hinge (B : Cloak M n) where
  C : Space R.k
  D : Space R.k
  c : C ⟶ S.atlas l
  p : B.Q.space ⟶ C
  ds : D ⟶ B.S.space
  dq : D ⟶ B.Q.space

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

def ray (B : Cloak M n) : A B.Q.space :=
  c1 (B.e.stamp.L.pull (B.q ≫ M.spIncl))

variable [ChartChow R.k] [Good (pt R.k)] {B : Cloak M n}

structure Daylight (H : B.Hinge) (m : ℕ) where
  base : H.p ≫ H.c = B.Q.map
  sq : IsPullback H.ds (H.dq ≫ H.p) B.S.map H.c
  dim : DimLE M.special.space (S.overhead l + S.dim : ℤ)
  atlas : Good (S.atlas l)
  strict : BProper B.S.map
  center : BProper H.c
  bubble : BProper H.p
  spokes : BProper H.dq
  bound : ∀ i : ℤ, S.overhead l + S.dim - m < i → grade H.C i = ⊥
  y : ECy B.Q.space (S.overhead l + S.dim)
  θ : M.farm.Current S.dim
  x : CH B.S.space
  z : CH H.D
  push : ECy.push M.map θ = (Layer.plain S l).streamWater
  clip : ECy.clip (Set.range (ptMap B.q)) (M.farm.deposit S.dim θ) = ECy.push B.q y
  grade_y : ECy.eval (𝟙 _) y ∈ grade B.Q.space (S.overhead l + S.dim)
  mass [NeZero l] : AG.push B.S.map x = (S.atlasOp l).eval (ptClass R.k)
  cut [Good B.Q.space] : A.cap (𝟙 _) B.ray (ECy.eval (𝟙 _) y) = AG.push H.dq z
  joint [Good B.S.space] (u : QIdeal.Stamp B.S.space)
    (h : u.ideal = B.e.ideal.pull (B.s ≫ M.spIncl)) :
    A.pull H.ds (c1 u.L) = A.pull H.dq B.ray ∧ (eulerAt u.sec H.ds).eval x = z

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cloak

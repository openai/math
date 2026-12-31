module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Sound
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BrookeCurrent
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Pier

/-!
# Orientation data for strand water
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

namespace Brooke

variable {R : Roster}

/-- Universal parameter section. -/
def clockSec (R : Roster) : (QC.unit R.line).Sec := by
  refine ⟨fun x => core.proj R.p _ x, ?_⟩
  intro A B x y φ h
  subst y
  exact congrArg (fun g => g.hom x) (core.map_proj R.p φ).symm

section
variable (R : Roster) [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

abbrev lineOp : AbsOp R.line :=
  R.chartOp Unit ⟨fun x _ => x, fun _ _ => rfl⟩

def tick : Op R.origin := eulerAt (clockSec R) _

class Gauge : Prop where
  raw (S : Shape R) (l : ℕ) [NeZero l] :
    (S.atlasOp l).HasDegree (-(S.overhead l + S.dim))
  line : (lineOp R).HasDegree (-1)
  tick_degree : (tick R).HasDegree 1
  cancel : (lineOp R).chain (tick R) = Op.unit _
  farm {S : Shape R} {O : Layer S} (M : Farm O)
    (s : IsPullback (toPt _) M.spIncl R.origin M.t) :
    (tick R).base s = eulerAt M.param.sec M.spIncl

variable [ChartChow R.k] [Good (pt R.k)]

class Tide : Prop where
  point (x) : HasDim x 0 → 0 ≤ topCoeff _ x (ptClass R.k)
  raw (S : Shape R) (l : ℕ) [NeZero l] {P : Payload R.k} (hp : P.Valid)
    {Z : Space R.k} {a : Z ⟶ S.atlas l} {b : Z ⟶ P.space} (r : Rect a b) (x) :
    HasDim x (S.overhead l + ((S.dim + P.dim : ℕ) : ℤ)) →
    0 ≤ topCoeff _ x ((boxOp r (S.atlasOp l) P.op).eval (ptClass _))
  strand {S : Shape R} (O : Layer S) [NeZero O.level] {P : Payload R.k} (hp : P.Valid)
    (x) : HasDim x (O.fdim (S.dim + P.dim) + 1) →
    0 ≤ topCoeff _ x
      ((boxOp (prod.isPullback ..) O.totalWaterOp P.op).eval (ptClass _))

end
end Brooke
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

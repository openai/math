module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Olive
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BrookeCurrent
public import OAI.NumberTheory.Langlands.AG.EulerAt

/-! # Plain-layer specialization inputs -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {l : ℕ} {T : Trait S}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]

structure Morning (S : Shape R) (l : ℕ) : Prop where
  plain : PerfectQP (Layer.plain S l).space
  atlas : PerfectQP (S.atlas l)
  carries : Carries (S.olive l) (S.clip l 1).zeroSet
  olive [NeZero l] [Good (Layer.plain S l).space] :
    (eulerAt (S.clip l 1) (S.olive l)).eval
        (ECy.eval (𝟙 _) (Layer.plain S l).streamWater) =
      (S.atlasOp l).eval (ptClass R.k)
  sp {T : Trait S} {M : Model (Layer.plain S l) T} (h : M.Valid) :
    PerfectQP M.special.space ∧ PQPProper M.spIncl ∧ Carries M.spIncl M.param.sec.zeroSet

variable (R)
class MorningAPI : Prop where
  morning (S : Shape R) (l : ℕ) [NeZero l] : Morning S l

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

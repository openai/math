module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Visible
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Shadow
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.MotionAPI

/-!
# Uniform duration estimates imply horizontal membership
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac
open Jet

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

/-- Estimates for the whole cover. -/
def AllTests (D : B.R.wires.SubRightAct (TimeGroup G)) (M : PrimeMotion B.P G) : Prop :=
  ∀ A Y, Member D A Y →
    HasEstimate M (B.R.ofN A) (fun z => turn D A z Y)

variable {A : B.R.N} {Y : (B.R.ofN A).Cut}

variable [MotionAPI] {M : PrimeMotion B.P G}

theorem AllTests.family (h : AllTests D M) (hp : B.P.ValidOn M.retained)
    (hd : IsCover B D) (hy : Member D A Y) :
    M.sample.IsCoreFamily (B.R.ofN A) (fun z => turn D A z Y) where
  neutral := A.2
  visible z := (hy.move z).visible hd
  continuous := continuous_turn hd.continuous
  cheap z := hy.cheap hd _ (scale_back_lim z)
  matching := MotionAPI.matching hp (h A Y hy) (continuous_turn hd.continuous) hy.inv_dist

theorem AllTests.le [BorelSpace G] (h : AllTests D M) (hp : B.P.ValidOn M.retained)
    (read : Reads M) (hd : IsCover B D) : D ≤ M.D := by
  have inc : ∀ A Y, Member D A Y → Member M.D A Y :=
    fun A Y hy => read.core.mpr ⟨_, h.family hp hd hy, hy.one⟩
  refine SubRightAct.le_iff.mpr ⟨fun {A Y} => inc A Y, ?_⟩
  intro z A Y hy
  change Member D A Y at hy
  have act := read.action.eq_act (h.family hp hd hy) z
  rw [hy.one, ← read.turn z (inc _ _ hy)] at act
  exact act

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

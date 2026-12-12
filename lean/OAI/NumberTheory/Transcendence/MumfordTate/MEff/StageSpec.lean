module

public import OAI.NumberTheory.Transcendence.Eff.Tactic
public import OAI.NumberTheory.Transcendence.MumfordTate.M.StageCell
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Ncf
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CubeRep
public import OAI.NumberTheory.Transcendence.MumfordTate.MEff.ProbeSpec
public import OAI.NumberTheory.Transcendence.Eff.PrimesDefs

/-!
# Effective data for stages

Interface between the effective AG of measuring lines and the unified
certificate search.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open MumfordTate.M

/-- Frames for effective measurement geometry. -/
class StageRep (S : Stage) where
  [idx : ERep S.ι]
  [frame : NcfFrame S.C]
  simple : SimpleIndex S.ι

attribute [implicit_reducible, instance] StageRep.idx StageRep.frame

/-- Displayed stage. -/
structure DStage where
  stage : Stage
  [rep : StageRep stage]

attribute [instance] DStage.rep

def stageData (S : Stage) [StageRep S] : ETask :=
  getE S.n ∧ₑ finData S.ι ∧ₑ ncfData S.C ∧ₑ getE S.r ∧ₑ getE S.beacon ∧ₑ getE S.a

instance : ERep DStage :=
  ⟨fun T => stageData T.stage⟩

scoped macro "ESTAGE " S:ident ", " t:term : term =>
  `(ALL ($S:ident : Stage) [StageRep $S], stageData $S ⟶ₑ $t)

class StageEff : Prop where
  display (S : Stage) : Nonempty (StageRep S)
  enum : Can (enumerate DStage)
  fortified : Can (ESTAGE S, INPUT p, semi (S.Fortified p))
  base : Can (ESTAGE S, getE S.base)
  chart : Can (ESTAGE S, diagramData (S.C.chart S.C.aff))
  atChart : Can (ESTAGE S, cellData (S.atChart S.C.aff))
  atPt : Can (ESTAGE S, cellData (S.atPt S.a))
  ptChart : Can (ESTAGE S, getE (S.ptChart (S.at_aff S.a)))

namespace StageEff

attribute [scoped effect] enum fortified base chart atChart atPt ptChart

@[scoped effect] lemma data : Can (INPUT T : DStage, stageData T.stage) := by
  eff_intro (T,h)
  eff_apply h

@[scoped effect] lemma pack : Can (ESTAGE S, getE (DStage.mk S)) := by
  eff_intro S _ h
  eff_apply h

end StageEff

end OAI.NumberTheory.Transcendence.Effective

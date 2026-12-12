module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Prepared
public import OAI.NumberTheory.Transcendence.MumfordTate.MEff.StageSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.MEff.ProbeData
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiPull

/-! # Enumeration of prepared setups -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open MumfordTate.M Betti

def setupData (S : Setup) [StageRep S.toStage] : ETask :=
  stageData S.toStage ∧ₑ
    getE S.u ∧ₑ getE S.f ∧ₑ getE S.t ∧ₑ getE S.P ∧ₑ getE S.b

scoped macro "ESETUP " S:ident ", " t:term : term =>
  `(ALL ($S:ident : Setup) [StageRep ($S).toStage], setupData $S ⟶ₑ $t)

/-- Displayed setup. -/
structure DSetup where
  obj : Setup
  [rep : StageRep obj.toStage]

attribute [instance] DSetup.rep

instance : ERep DSetup :=
  ⟨fun d => setupData d.obj⟩

@[effect] lemma packSetup : Can (ESETUP S, getE (DSetup.mk S)) := by
  eff_intro S _ h
  eff_apply h

@[effect] lemma unpackSetup : Can (INPUT d : DSetup, setupData d.obj) := by
  eff_intro (d,h)
  eff_apply h

class PreparedEnum : Prop where
  enum [StiffGeometry] : Can (enumerate {d : DSetup // d.obj.Prepared})

end OAI.NumberTheory.Transcendence.Effective

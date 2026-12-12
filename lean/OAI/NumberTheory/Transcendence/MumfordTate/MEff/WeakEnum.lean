module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Pre
public import OAI.NumberTheory.Transcendence.MumfordTate.MEff.PreparedSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.MEff.GaugeTwo
public import OAI.NumberTheory.Transcendence.MumfordTate.MEff.FlagEff

/-! # Searching through weak premeasurements -/

@[expose] public section
noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence.Effective

open MumfordTate.M Betti
open scoped StageEff

local notation "s" => algebraMap ℚ ℂ

/-- Anchor cohomology as a gauge vertex. -/
@[implicit_reducible] def setupVertex (S : Setup) [StageRep S.toStage] : DGaugeVertex s :=
  .pack _ _ S.b

variable [StageEff]

@[effect] lemma can_setupVertex : Can (ESETUP S, getE (setupVertex S)) := by
  unfold setupVertex
  eff

class WeakEnum : Prop where
  enum [StiffGeometry] : Can (INPUT p, enumerate {d : DSetup // d.obj.Weak p})

variable [GaugeTwo] [ESABase]

omit [StageEff] [GaugeTwo] in
@[effect] lemma esaC_ratCastFun : Can (esaC (⇑s)) := by
  eff_change esa (fun (_ : Unit) (x : ℚ) => s x)
  esa_eff

private lemma stable : Can (ESETUP S, semi S.Stable) := by
  eff_intro' S
  eff_apply GaugeTwo.can ℚ s (setupVertex S) (setupVertex S) (fun x =>
    IsGood x.1.val S.P.bC.val S.P.bC.val ((x.2.2.val () ()) ^ S.r) (tblock x.1.val))
  all_goals esa_eff

theorem WeakEnum.assemblyStep [PreparedEnum] : WeakEnum where
  enum := by
    intro inst
    eff_intro p
    eff_enum fun w : {d : {d : DSetup // d.obj.Prepared} //
        d.val.obj.Fortified p ∧ d.val.obj.Stable} =>
      ⟨w.val.val, w.val.property, w.property.1, w.property.2⟩
    · rintro ⟨d,h⟩
      exact ⟨⟨⟨d,h.toPrepared⟩,h.fortified,h.stable⟩,rfl⟩
    · eff [PreparedEnum.enum, stable]
    · eff

end OAI.NumberTheory.Transcendence.Effective

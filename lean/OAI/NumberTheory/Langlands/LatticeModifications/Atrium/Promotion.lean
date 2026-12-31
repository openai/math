module

public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Ecology
public import OAI.NumberTheory.Langlands.LatticeModifications.Physical
public import OAI.NumberTheory.Langlands.LatticeModifications.Camp
public import OAI.NumberTheory.Langlands.LatticeModifications.Stool
import OAI.NumberTheory.Langlands.LatticeModifications.Usher

/-! # Guide and playhouse, for any subset of the good outposts -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable [VelocityKit.{0}]

theorem Atrium.Ecology.guide {W : Atrium S} {c : Census} (h : W.Ecology c)
    (good : ∀ o : Outpost W.bg, S.Scope o.p → Prop)
    (sub : ∀ {o l}, good o l → W.good o l) :
    Camp.Guide S W.bg good := by
  exact Camp.stageGuide good (fun _ _ g => h.income (sub g)) (fun _ _ g => h.torque (sub g))

theorem Atrium.playhouse (W : Atrium S) [W.Physical]
    (good : ∀ o : Outpost W.bg, S.Scope o.p → Prop)
    (sub : ∀ {o l}, good o l → W.good o l) :
    Playhouse S W.bg good := by
  apply stagePlayhouse
  intro _ _ g
  obtain ⟨p, e⟩ := (sub g).2
  exact (W.member p e).choir

end OAI.NumberTheory.Langlands.LatticeModifications

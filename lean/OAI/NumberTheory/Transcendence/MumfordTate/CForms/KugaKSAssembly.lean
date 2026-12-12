module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.KugaKSInputs
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.KugaReady
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ModelTheorem
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ConjJump
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysTheory
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorDetection
public import OAI.NumberTheory.Transcendence.Deep.Frob.Conclusion

/-! # Kuga–Sato for actual geometric systems -/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga

open Deep

theorem KSInputs.assemblyStep
    [ConjJump] [SysTheory] [G.ModelTheorem]
    (cr : PP.ModelCrystalline) (det : Detector.Detection)
    (ready : ReadyKit) (bridge : Bridge) :
    KSInputs := by
  intro pp hm
  have j : RealJump := fun _ hx => ArchGeometric.conjJump hx
  have r : Ready (sysRule pp ⊥) := ready j (sysRule pp ⊥) fun _ => rfl
  have g := G.ModelTheorem.final pp
  have c : ComparisonAll (Geometric pp) := g.comparisonAll
  obtain ⟨ks,p,rz⟩ := bridge _ _ _ (sysRule pp ⊥)
    g.toNumerical c g.classes le_rfl (sysRule_natural pp bot_le)
    r (det pp inferInstance (cr pp hm))
  exact ⟨ks, ⟨tateSys, g.toBasic, c, tateSys_P_apply, p⟩, rz⟩

end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga

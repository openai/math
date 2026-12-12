module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysFacts
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Artin
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtArtin

/-! # Realization of Artin systems -/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate
open Cell Groups

variable [RealizationKit] (pp : Deep.PP) [SysFacts pp]

theorem artinFrames_sys (k : Type) [Field k] [NumberField k] [DecidableEq (k →+* ℂ)]
    (s : ℚ →+* ℂ) :
    ((artinFrames k s).sys pp ⊥).ArtinSystem (fun i => artinD k ((artinFrames k s).d i)) where
  period := artinFrames_period k s
  hodge x := (archRule_natural ⊤).slot_artin k s x (fun _ => .top)
  rho p := etTransC_artin k p s
  pad p ι := (sysRule_natural pp le_rfl).slot_artin k s (.pad p ι) (fun _ => .qbar_of_alg)

theorem geometric_artinSupply : ArtinSupply (Geometric pp) := by
  classical
  intro L _
  exact ⟨FI.of (L →+* ℂ), (artinFrames L (algebraMap ℚ ℂ)).sys pp ⊥,
    (sysRule pp ⊥).geometric_rat _,
    (artinFrames_sys ..).artinFor (s := algebraMap L ℂ) (fun x hx => ⟨⟨x,hx⟩,rfl⟩)⟩

end OAI.NumberTheory.Transcendence.MumfordTate

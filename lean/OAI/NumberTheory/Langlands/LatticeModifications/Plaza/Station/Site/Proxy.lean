module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Outer
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Desk
import OAI.NumberTheory.Langlands.LatticeModifications.EmissionCanopy

/-!
# Availability of proxy pads
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
open _root_.Filter

open ArithmeticIntersections Arith Supply Solo Wall
set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}

variable {I : Type} {U : UFrame I} (H : Station W U)

variable {H} [W.Installed] [Solo.Desk W]
  {D : Daylight S} {r : Reservoir}

lemma Site.proxy (s : H.Site D r) {F'} (sub : F' ⊆ H.P.face) :
    ∃ j, H.Proxy F' j := by
  have h := (s.viable.duty.dawn U).sunrise ⊤
  exact ⟨_, h.landing (t := H.i.tempo) sub
    (s.apt.valid.tempo _ (Finset.mem_singleton_self _)) 0, le_refl _⟩


end OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station

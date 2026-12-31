module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crest.Exposure
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.OasisRig

/-!
## The actual installation
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crest

open Oasis Supply Stereo

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {Fnd : Foundry B S} {s : Fnd.Shop} {p : Nat.Primes} {l : S.Scope p} {H : Fleet B.rates p}
  {m : Place.Actual B p} (h : m.Warranty s l H)

@[expose] def rig : Rig s m.outpost l :=
  ⟨(m.issuer h.polished).tailor, h.plate.win, h.plate.ask, negative h⟩

lemma rig_exposes : (rig h).Exposes :=
  fun r _ A X hw => exposed h r A X (zero_lt_one.trans_le hw)

end OAI.NumberTheory.Langlands.LatticeModifications.Crest

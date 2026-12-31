module

public import OAI.NumberTheory.Langlands.LatticeModifications.Legation.Pack
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Gem
public import OAI.NumberTheory.Langlands.WireSys.Attained

/-!
Lineup of common arithmetic comparisons and turns into actual donors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Billet

open ArithmeticIntersections Arith Supply Wall Filigree Solo
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  [Serre.Available.{0}]
  {W : Palace S} {R : Type}

abbrev near (a : S.QuakeShape) {p} (l : S.Scope p) (X : Col → S.clock.Color) :
    Terrain l (fun _ => a) := ⟨X, fun _ => false, ⟨fun _ _ => FieldSetup.Coil.beta p⟩⟩

/-- Asking exactly for the ordinary legality upgrade needed at the row. -/
def Ramp (a : S.QuakeShape) {p} (l : S.Scope p) : Prop :=
  a.Ordinary → ∀ {f X}, Terrain.Legal f (near a l X) → Terrain.Fits f (near a l X)

omit [HaveSun] [GenericKit] [Wires.ExtensionKit] [VelocityKit] [Serre.Available] in
lemma Ramp.free {a : S.QuakeShape} {p} {l : S.Scope p} :
    Ramp a l := by
  intro ord f X legal
  have o : ∀ s ∈ f.slots, ((near a l X).venue.quake s).Open :=
    fun _ _ => .inl ord
  have d : ∀ s ∈ f.slots, ((near a l X).venue.quake s).Divided :=
    fun _ _ => .inl ord
  constructor <;> assumption

omit [HaveSun] [GenericKit] [Wires.ExtensionKit] [VelocityKit] [Serre.Available] in
set_option linter.unusedVariables false in -- h no longer needed, preserved for compatibility
lemma Ramp.of_resolved {a : S.QuakeShape} {p} {l : S.Scope p}
    (h : (⟨a, fun _ => FieldSetup.Coil.beta p⟩ : l.Quake).Resolved) :
    Ramp a l :=
  Ramp.free

structure Lineup (W : Palace S) (R : Type) where
  a : S.QuakeShape
  seat : Seat W
  donor : R → Donor W
  turn (d) : seat.sys.Emb (donor d).out.sys
  neutral (d : R) (s) : Neutral (donor d).l.perm (a.profile s).word

namespace Lineup

variable (L : Lineup W R)

abbrev g (d : R) := Rise.single L.a (L.neutral d)
abbrev t (X) (d : R) := near L.a (L.donor d).l X
abbrev pack (h : Face) (X : Col → S.clock.Color) : Legation.Pack W R where
  seat := L.seat
  donor := L.donor
  turn := L.turn
  y _ _ := L.a
  t := L.t X
  face := h
  sched := ⟨fun _ => false, X, 0, 0⟩
  offset _ := 0

structure Ready : Prop where
  finite : Finite R
  attained : L.seat.sys.Attained
  independent : L.seat.sys.Independent
  ordinary : L.a.Ordinary
  ramp (d) : Ramp L.a (L.donor d).l
  leg : Nonempty S.Leg

end Lineup

end OAI.NumberTheory.Langlands.LatticeModifications.Billet

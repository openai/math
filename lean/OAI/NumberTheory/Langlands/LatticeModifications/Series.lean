module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dais.License
public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Lineup.Low

/-!
# At a lineup licensure is automatic

Ordinary request shared across lineup.
At ready lineup and palette with trip,
through **any** row's safe event, with pair face fitting,
we'll be able to invoke station entry whenever there's a mask sticker.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  {W : Palace S}
  {D : Daylight S}

open Billet Legation Dais

variable {R : Type}

namespace Billet.Lineup

/-- Era station requested at lineup row `d`. -/
abbrev topic (L : Lineup W R) {s : Slam.Slate S} (h : Face) (d : R)
    (e : Slam.Event s (L.g d)) (ribbon : Slam.Drop s) : Topic W :=
  ⟨((L.pack h s.X).pulp d).stay, _, s, e, ribbon⟩

end Billet.Lineup

/-- At any ready lineup and palette with trip, each docket
(at any row, safe event with face fit) is licensed. -/
structure Dais.Series (W : Palace S) (D : Daylight S) : Prop where
  licenses {R : Type} {L : Lineup W R} {s : Slam.Slate S} {h : Face} {d : R}
      {e : Slam.Event s (L.g d)} {ribbon : Slam.Drop s} :
    L.Ready → L.Trip h s.X → ribbon.pair.face ⊆ h → e.Safe D →
    (L.topic h d e ribbon).Licensed D

theorem Billet.Lineup.licensed (ok : Series W D) {L : Lineup W R} {s : Slam.Slate S}
    {h : Face} {d : R} {e : Slam.Event s (L.g d)} {ribbon : Slam.Drop s}
    (ready : L.Ready) (trip : L.Trip h s.X) (fits : ribbon.pair.face ⊆ h) (safe : e.Safe D) :
    (L.topic h d e ribbon).Licensed D :=
  ok.licenses ready trip fits safe

theorem Dais.series [Diplomatic W]
    (sent : ∀ {R : Type} (L : Lineup W R), L.Ready →
      ∀ {h X}, L.Trip h X → (L.pack h X).Sent) :
    Series W D where
  licenses ready trip fits safe :=
    letI := ready.finite
    ⟨safe, fits, (sent _ ready trip).viable _, ready.attained⟩

end OAI.NumberTheory.Langlands.LatticeModifications

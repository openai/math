module

public import OAI.NumberTheory.Langlands.LatticeModifications.Legation.Pack

/-!
# Appointments by calendar meetings

Compare the all-rates hypothesis (`Hydra`). Here we restrict the primitive
horizontal joint occupation axiom to unary words on badge inventory in the
particular era calendars actually asked for, at typical epochs.

And we can go back. E.g., a single viable appointment even for an
unspecified horizontal agenda suffices for this second route to viability,
even changing the horizontal system to a larger one and varying the turns.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Filter ArithmeticIntersections Arith Solo Legation

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}] {D : Type}

namespace Legation

def Meets {W : WireSys B.N} (x : D → Row S W) (f : Face) : Prop :=
  ∀ {I : Type} {U : UFrame I} (d : Deck U), d.Under f → ∀ᶠ i in U.f,
    ∀ A ⊆ (d.tray i).badges, A.slots.card = 1 →
      ∃ m, ∀ k, (x k).Wins (d.epoch.inn i) A (fun j => (d.tray j).badgeZoom) m

lemma Meets.restrict {W : WireSys B.N} {x : D → Row S W} {f : Face}
    (h : Meets x f) {E : Type} (j : E → D) : Meets (x ∘ j) f := by
  intro I U d hd
  filter_upwards [h d hd] with i hi A a one
  obtain ⟨m, hm⟩ := hi A a one
  exact ⟨m, fun k => hm (j k)⟩

end Legation

variable [HaveSun] [Wires.ExtensionKit.{0,0}] {W : Palace S}

abbrev Solo.Pulp.conclave (P : Pulp W) (x : Seat W)
    (turn : D → x.sys.Emb P.out.sys) : Pack W D where
  seat := x
  donor _ := P.toDonor
  turn := turn
  y _ := P.y
  t _ := P.t
  face := P.face
  sched := P.sched
  offset _ := P.offset

namespace Legation

def Pack.Attends (p : Pack W D) : Prop :=
  Meets p.row p.face ∧ ∀ k, (p.pulp k).Fits

class Congress (W : Palace S) : Prop where
  attends_iff {D : Type} [Finite D] (p : Pack W D) :
    p.Attends ↔ ∀ k, (p.pulp k).Viable
  lifts {P : Pulp W} (v : P.Viable) (x : Seat W) {D : Type}
    (turn : D → x.sys.Emb P.out.sys) (e : P.seat.sys.Emb x.sys)
    (h : ∀ d X (c : P.seat.sys.pred X), turn d (e c) = P.turn c) :
    (P.conclave x turn).Attends

lemma Pack.Attends.viable [Congress W] [Finite D] {p : Pack W D}
    (h : p.Attends) (k : D) : (p.pulp k).Viable :=
  (Congress.attends_iff p).mp h k

end Legation

lemma Solo.Pulp.Viable.conclave [Congress W] [Finite D] {P : Pulp W}
    (v : P.Viable) (x : Seat W) (turn : D → x.sys.Emb P.out.sys)
    (e : P.seat.sys.Emb x.sys)
    (h : ∀ d X (c : P.seat.sys.pred X), turn d (e c) = P.turn c)
    (d : D) : ((P.conclave x turn).pulp d).Viable :=
  (Congress.lifts v x turn e h).viable d

end OAI.NumberTheory.Langlands.LatticeModifications

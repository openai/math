module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Single
public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Canopy
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon.ParAvion
public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Cleared
import OAI.NumberTheory.Langlands.LatticeModifications.Gauze.Restock
import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Widen

/-!
# Unary settlement (weak sense), muted station

Used towards the anchoring proof (contact-equations).
For a `MornX` job on a one-slot word restricted by `Single`, at the muted station,
obtain clearance. Use deletion after tightening the fastest scanner.
Score upgrade downstream.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} {I : Type} [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Beacon B I} {l : S.Scope o.p} {D : Daylight S}

theorem quiet (hlie : S.OkLie) (light : o.Light l D) (mail : o.MailX l) {y}
    (r : Station I l y) (A) (U : UFrame I) [U.CI] {j} (f : Fleck r.v j) (a : ℝ) :
    Stack.Single r A → D.MornX U (Stack.mute r) A f a →
      ∃ hv, (o.leaseX (Stack.mute r) A f).Cleared (U := U) hv a := by
  intro single m
  let w := Stack.mute r
  obtain ⟨b, first⟩ := Gauze.exists_first (r := w) m.slots ⟨single.equal, single.mild⟩ m.valid
  let n := Gauze.tighten w b
  have paid : ∃ hc, (n.lease A f (o.capX n A)).Settled (U := U) hc a :=
    Gauze.settled (T := fun i => ⟨(r.s i).color, (r.s i).side, r.v i⟩)
      (t := ⟨r.s0.color, r.s0.side, r.v0⟩) light mail m first
  rw [show o.capX n A = o.capX w A from first.capsule m.slots o.vox B.gears] at paid
  obtain ⟨hc, narrow⟩ := paid
  refine ⟨hc, narrow.cleared.widen ?_ rfl ?_⟩
  · have big := m.valid.flight.big b first.fast.1
    exact (Gauze.eventual_inside (r := w) (A := A) (a := b) hlie big first.mild).mono
      fun _ h _ P hx => ⟨hx.1, h P hx.2⟩
  · obtain ⟨_, h⟩ := m.firstLight
    exact fun _ hv => light.roof m.valid m.ordinary m.slots m.native h hv

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon

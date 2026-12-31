module

public import OAI.NumberTheory.Langlands.LatticeModifications.Basin.Endpoint
import OAI.NumberTheory.Langlands.LatticeModifications.Storm.Insurance

/-!
# K credentials serving a roster

Given even one valid appointment as here, we can get
one recipe booked everywhere (at valid appointments
with same banner). Also, at a covered sticker and mask,
we get one sequence of actual horizontal cuts
working through all those appointments.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Basin

set_option autoImplicit false
open ArithmeticIntersections Arith Supply ArithmeticShtukas Billet _root_.Filter
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} {I : Type} {L : Lineup W I} {J : S.Leg → Bool}
  {hot : Hot L J} {D : Daylight S} {h : Face} {X : Col → S.clock.Color}
  {R : Type} {U : UFrame R} [U.CI]
  {b : Banner L h} {c : Cell b}
  {d : Deck U} {m : (L.seat.script.theme R).Records}

theorem Earn.booked (e : Earn hot D h X)
    (v : c.Valid hot D X)
    (k : c.rider.rank (c.t X) d m) :
    ∃ z : (b.counter.seated d m).sheets, ∀ c' : Cell b, c'.Valid hot D X →
      c'.rider.Booked (c'.t X) d m z := by
  obtain ⟨z, g⟩ := ((e.bolt _ _ v v).left k).1
  exact ⟨z, fun _ v' => ((e.bolt _ _ v v').booked ..).mp g⟩

theorem Earn.joint (e : Earn hot D h X)
    (v : c.Valid hot D X)
    (k : c.rider.rank (c.t X) d m)
    {t} (ht : (b.counter.series d m).Covers b.counter.high.Wide t) (Ω) :
    ∃ p, (∀ c' : Cell b, c'.Valid hot D X →
      (b.counter.series d m).Reads (c'.rider.meet (c'.t X) U) t Ω p) ∧
      ∀ᶠ i in U.f, Slot.Tatted
        (((b.counter.series d m).note b.pair.x b.pair.y t i).unload S L.seat.sys (p i)) := by
  obtain ⟨p, g, tat⟩ := ((e.bolt _ _ v v).left k).2 t ht Ω
  exact ⟨p, fun _ v' => ((e.bolt _ _ v v').reads_iff k ht Ω p).mp g, tat⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Basin

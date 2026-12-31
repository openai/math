module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dais.Topic
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Scene
public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.LatticeModifications.Conference
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Beat

/-!
# At a licensed stationary aperture

Every ordinary rank appointment through this pair
at these horizontal wires is in play.
License depends only on event geometry, palette fitting,
and ordinary data (wires, viability). At this point
we neither require nor produce any mask/wage activation at M.

Also a constructor starting with horizontal wire datum, event
and a single test (Hydra or Meets).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dais

set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  {W : Palace S}
  {D : Daylight S}

namespace Topic

variable (q : Topic W)

/-- Qualification of the Era appointment setting. The safe geometry,
fit of the ordinary palette, viability for the ordinary receipts, and
attainment are properties of input data. In particular no positive-mask
receipts or station comparison outcomes assumed. -/
structure Licensed (D : Daylight S) : Prop where
  safe : q.e.Safe D
  fits : q.Facet ⊆ q.P.face
  viable : q.p.Viable
  attain : q.P.seat.sys.Attained

variable {q}

lemma Licensed.scene (h : q.Licensed D) : q.P.Scene q.t q.θ 1 D where
  sky := h.safe.play_sky q.ribbon _ h.fits
  vi := h.viable
  pos := zero_lt_one

/-- An ordinary rank appointment (in fact, at any name). -/
lemma Licensed.rank_main (h : q.Licensed D) (n : ℕ) :
    ∃ m, q.Rank ⟨q.Facet, mainTempo, n, m⟩ := by
  let := standardLaw
  exact q.has_rank h.viable StandardLaw.main_valid n le_rfl h.fits

end Topic

open Legation

/-- Data of era event, horizontal wires, turn, ordinary palette and displacement.
No alignment/viability assumed. -/
structure Host (W : Palace S) where
  donor : Donor W
  seat : Seat W
  turn : seat.sys.Emb donor.out.sys
  g : Rise donor.l Unit
  s : Slam.Slate S
  e : Slam.Event s g
  ribbon : Slam.Drop s
  face : Face
  offset : S.Leg → ℝ

namespace Host
variable (x : Host W)

abbrev pack : Pack W Unit where
  seat := x.seat
  donor _ := x.donor
  turn _ := x.turn
  y _ _ := x.g.y ()
  t _ := x.s.t x.g
  face := x.face
  sched := Schedule.prefab x.offset x.s.X
  offset _ := x.offset

/-- Singleton appointment at a prescribed seat, displacement and donor. -/
abbrev topic : Topic W :=
  ⟨(x.pack.pulp ()).stay, x.g, x.s, x.e, x.ribbon⟩

variable {x}

theorem fits (safe : x.e.Safe D) (covers : x.topic.Facet ⊆ x.face) :
    x.topic.p.Fits where
  nonempty := x.topic.nonempty.mono covers
  fits := safe.slate.fit safe.cusp x.face
  price := rfl
  displacement a _ := Slam.relative_displacement x.offset (x.s.X a)

theorem licensed [Diplomatic W]
    (safe : x.e.Safe D) (covers : x.topic.Facet ⊆ x.face)
    (attain : x.seat.sys.Attained) (hydra : Hydra x.pack.row x.face) :
    x.topic.Licensed D := by
  have sent : x.pack.Sent := ⟨hydra, fun _ => fits safe covers⟩
  exact ⟨safe, covers, sent.viable (), attain⟩

theorem licensed_of_meets [Congress W]
    (safe : x.e.Safe D) (covers : x.topic.Facet ⊆ x.face)
    (attain : x.seat.sys.Attained) (h : Meets x.pack.row x.face) :
    x.topic.Licensed D := by
  have att : x.pack.Attends := ⟨h, fun _ => fits safe covers⟩
  exact ⟨safe, covers, att.viable (), attain⟩

end Host

end OAI.NumberTheory.Langlands.LatticeModifications.Dais

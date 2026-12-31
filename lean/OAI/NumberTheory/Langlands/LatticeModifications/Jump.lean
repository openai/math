module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Literal
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Donor.Single
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Motion

/-!
# Mirroring a seat Era on a single donor

Same passive specialization as the actual trip. Here land on the *horizontal*
Era, with exact schedule and literal agenda projection. The lifted active
wire embeddings induce calendar movement all the way to lenses and tint
matching; thus Era machinery (including movement of positive receipts)
can be applied across the projection.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp

open ArithmeticIntersections Arith Supply Emission Couture Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}
variable {I : Type} {U : UFrame I}
variable (P : Pulp W) (y : P.Suit)
variable [VelocityKit.{0}]

abbrev mirror : Pulp W :=
  P.single y P.face P.t P.sched P.offset

variable [Reamp.{0}] [Serre.Available.{0}]

abbrev jump (U : UFrame I) :
    Shift (P.seat.years I) (.id U) ((P.mirror y).seat.years I) :=
  W.hall.shift P.seat.dress _ (fun _ => W.hall.look y) (P.route I I)

abbrev JumpDone (U : UFrame I) :=
  W.hall.Done P.seat.dress (.id U) (fun _ => W.hall.look y) (P.route I I)

structure Jumps : Prop where
  done {I : Type} (U : UFrame I) : P.JumpDone y U
  ignited {I : Type} (U : UFrame I) :
    (P.jump y U).Ignited (P.seat.dials I) ((P.mirror y).seat.dials I)

omit [Reamp] [Serre.Available] in
theorem Fits.mirror {P : Pulp W} (h : P.Fits) (y : P.Suit) : (P.mirror y).Fits :=
  Donor.fits_single _ y _ _ h.nonempty h.fits h.displacement

variable {P y} {g : Face} {d : Deck U} {m : (P.seat.script.theme I).Records}

omit [Reamp] [Serre.Available] in
theorem RankDeck.mirror (h : P.RankDeck g d m) (v : P.Viable) (y : P.Suit) :
    (P.mirror y).RankDeck g d (P.project m) where
  ne := h.ne
  under := h.under
  covers := h.covers
  ok := {
    toOK := (h.realize_ok v).toOK
    tray := h.ok.tray
    scale := by
      filter_upwards [h.ok.scale] with i hi t ht
      change (m.scale i).factor t = _
      specialize hi t ht
      change (m.scale i).factor t = (P.ask.scale _).factor t at hi
      rw [v.price] at hi
      exact hi
  }

theorem RankDeck.hit (h : P.RankDeck g d m) (v : P.Viable) (j : P.Jumps y) :
    (P.jump y U).calendar.Match m (P.project m) := by
  apply (j.ignited U).stable.accepts _
  · exact h.ok.sound h.under.valid
  · exact (h.mirror v y).ok.sound h.under.valid
  · exact ⟨Eventually.of_forall fun _ => rfl, Eventually.of_forall fun _ =>
      P.project_on m U _ _⟩

variable (P y)

theorem jump_links (U : UFrame I) (m : (P.seat.script.theme I).Records) :
    (P.jump y U).Links m (P.project m) :=
  ⟨Eventually.of_forall fun _ => rfl, Eventually.of_forall fun _ =>
    P.project_on m U _ _⟩

omit [VelocityKit] [Reamp] [Serre.Available] in
theorem project_rate (U : UFrame I) (m : (P.seat.script.theme I).Records) (f : Face) :
    m.Rate (UFrame.Branch.id U).reindex (P.project m) f 1 where
  pos := zero_lt_one
  tendsto := by
    refine tendsto_const_nhds.congr (fun i => ?_)
    exact (div_self ((m.scale i).unit_pos _).ne').symm

def glare : P.seat.dress.port.sys.Emb y.port.sys :=
  P.seat.dress.direct_full.liftEmb y.direct P.turn.op

variable {P y}

omit [VelocityKit] [Serre.Available] in
theorem glare_base {X} (x : P.seat.sys.op.pred X) :
    P.glare y (P.seat.dress.direct.base x) = y.direct.base (P.turn.op x) :=
  WireSys.Amplifier.liftEmb_base ..

set_option backward.isDefEq.respectTransparency.types false in
/-- Exact active reading of ordinary wire cuts along the calendar day. -/
lemma Jumps.tints (h : P.Jumps y) (U : UFrame I) (i : I) (m n ok X x z) :
      let F := ((P.jump y U).calendar.day i).foot m n ok
      (F.lens.clasp (F.src.cross X)).Tints x z ↔
        P.glare y x = z i := by
  have baked := eventually_pure.mp (h.done (I := I) ⟨pure i⟩)
  refine ((baked.printed.ticket m n ok).tracks_iff X x z).symm.trans ?_
  rw [Hallway.tour_tracks]
  change Tendsto (fun j => dist (P.glare y x) (z j)) (pure i) (nhds 0) ↔ _
  simp [Tendsto]

omit [VelocityKit] [Serre.Available] in
theorem glare_close (i) {X} (x : P.seat.sys.op.pred (tObj (W.M.bat i) X)) :
    P.glare y (P.seat.dress.direct.close i x) = y.direct.close i (P.turn.op x) :=
  WireSys.Amplifier.liftEmb_close ..

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp

namespace OAI.NumberTheory.Langlands.LatticeModifications.Legation

open ArithmeticIntersections Arith Solo

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

class Airport (W : Palace S) : Prop where
  jumps (P : Pulp W) (y : P.Suit) : P.Jumps y

end OAI.NumberTheory.Langlands.LatticeModifications.Legation

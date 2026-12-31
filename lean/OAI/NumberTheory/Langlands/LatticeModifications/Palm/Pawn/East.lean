module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn.Flies
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn.Ration
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.FeedAbacus
import OAI.NumberTheory.Langlands.LatticeModifications.Certify
import OAI.NumberTheory.Langlands.LatticeModifications.Stairs

/-!
# The XP light, with the positive-yaw spacing
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn

open Supply Emission PIT XP Keel Lab DG Probe

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {b : x.Buttons} {n : ℕ → ℕ} (P : Pawn x U F m p)

variable [Serre.Available.{0}]

/-- Production inputs. -/
structure East (n : ℕ → ℕ) : Prop where
  base : P.base.Production (wedge F P.a).cone (F.light n)
  bill : P.bill.Production (wedge F P.a).cone (F.light n)

variable {P} (h : P.Fits b n)

namespace Fits

include h in
lemma quorum_lift [RiseLaw] (z : Seal.Mode) :
    Lift (A := P.scene) (B := P.bill.scene (wedge F P.a).cone) z P.quorum 1 := by
  exact XP.elevate (f := P.pull) (q := fun i => p i.2) (u := fun i => P.s i.2)
    (.mk P.J) h.t h.small h.large (P.pull.tendsto.eventually h.shade) z

end Fits

namespace East

variable (e : P.East n) {t : P.Spine}
include e

include h in
lemma axle_high (k : t.Tied) : t.axle.High := by
  have g : t.whole.High :=
    fun i => e.bill.toStocked.high k.flat.pencil (fan_enters h.face h.pos) (P.quorum.obj i)
  exact fun _ => (g _).and (g _)

variable [CanvasLaw] [CastLaw]

lemma ready : P.scene.Ready := e.base.valid.ready
lemma bench (z) : (P.scene.sec z).P.Bench (F.light n) := e.base.valid.bench z

include h in
lemma feeds [RiseLaw] [Test.RFLaw] (k : t.Tied) (z : Seal.Mode) :
    (P.scene.sec z).Feeds (H := P.flatHeart) (P.scene.gen z) P.sweep t.axle 1 := by
  obtain ⟨f,w⟩ := h.quorum_lift z
  have p := Venue.Passport.of_shows (e.bench z) (e.bill.valid.bench z)
    (Route.enters_id _) (F := f) w.shows
  refine Venue.Feeds.restrict (R := t.whole) ?_ (t.whole.matchTrim _)
  rw [← one_mul (1:ℝ)]
  exact ((e.bill.feeds z k.flat).pre P.quorum).comp p.safe (fun _ => rfl)
    (F := f) (fun _ hz => p.quotes hz) w.gen

end East

end OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn

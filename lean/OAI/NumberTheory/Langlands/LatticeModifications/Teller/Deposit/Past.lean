module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Floatwheel.Shifter
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Service
import OAI.NumberTheory.Langlands.LatticeModifications.Pane
import OAI.NumberTheory.Langlands.LatticeModifications.SlideView
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.LoginProof

/-!
# Retaining earlier horizontal probes

Across palette and stock expansion into a posed unary chamber.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

open PIT Wall Supply Emission
open scoped Ac

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {T : Theme I} {x : Years K T} {U : UFrame I}
    {F G : Face} {m n : T.Records}
    {p : x.Wide} {b : x.Buttons} {j : ℕ → ℕ} {d : Deck U} {r : ℝ}
    {R : Roster} {S : Wall.Shape R} {P : Counter S G}
    {D : Deposit (n.station U G) (x.wide p n) P}

namespace Deposit

section
open ULPlan _root_.Filter

private abbrev concourse (x : Years K T) (U : UFrame I) (F : Face) (m : T.Records) :=
  ((x.stage U).bill F m).openGate

private abbrev pastVisit (D : Deposit (n.station U G) (x.wide p n) P) (F : Face) (m : T.Records) :=
  Visit (M := x.machine m) (R := (x.machine n).R)
    (concourse x U F m) (D.paint.bill.booth D.office) 0

private lemma current {s t} (u : pastVisit D F m s t) : pastVisit D G n s t where
  left := by cases u.rename; exact ⟨u.right.swarm, u.right.swarm.white⟩
  right := u.right
  rename := u.rename

variable (cover : (m.station U F).TwinCover (x.machine m) (x.machine n).R)
include cover

private lemma reread {s t} (u : pastVisit D F m s t) :
    ∀ᶠ i in U.f, (x.viewer n).obj s.box i = (x.viewer m).obj s.box i :=
  ((x.viewer m).twin_obj cover u.left.swarm.toShoal.holds rfl).mono fun _ => Eq.symm

private def readIso {s t} (u : pastVisit D F m s t) :
    IsoA ((concourse x U G n).reader.obj s) ((concourse x U F m).reader.obj s) :=
  rankedJump (reread cover u)

private lemma reread_square {s t s' t'}
    (u : pastVisit D F m s t) (u' : pastVisit D F m s' t')
    {f : MX _ s.box s'.box} {g}
    (twin : MX.TwinAt (M := x.machine m) (R := (x.machine n).R) (m.station U F) f g) :
    (concourse x U G n).reader.map _ _ g ≫ₐ (readIso cover u').hom =
      (readIso cover u).hom ≫ₐ (concourse x U F m).reader.map _ _ f :=
  rankedJump_square (reread cover u) (reread cover u')
    ((twin.viewer cover (x.viewer m)).mono fun _ e => e.symm.jump)

abbrev Across (D : Deposit (n.station U G) (x.wide p n) P) (F : Face) (m : T.Records) :=
  Login (M := x.machine m) (R := (x.machine n).R)
    ((x.stage U).bill F m).openGate (D.paint.bill.booth D.office) 0

private def pastLogin (L : D.Across G n) :
    D.Across F m where
  af := L.af
  scales := L.scales
  iso u := (L.iso (current (m := m) u)).trans (L.af.iso (readIso cover u))
  sync u v := by
    intro f g twin _
    cases u.rename
    cases v.rename
    have r : MX.TwinAt (R := (x.machine n).R) (n.station U G) g g :=
      ⟨rfl, rfl, u.right.swarm.toShoal.holds, v.right.swarm.toShoal.holds,
        .of_forall (fun _ _ _ _ => Car.Twin.refl _)⟩
    obtain ⟨a, b⟩ := L.sync (current (m := m) u) (current (m := m) v) r trivial
    refine ⟨a, ?_⟩
    rw [IsoA.trans_hom, IsoA.trans_hom, ← Mor.seq_assoc, b, Mor.seq_assoc, Mor.seq_assoc]
    simp only [AF.iso_hom, ← AF.map_seq, reread_square cover u v twin]
end

open DG

/-- The literal composite seed inclusion, through bare broadening. -/
def pastDoor (D : Deposit (n.station U G) (x.wide p n) P)
    (i : (x.stage U).Includes F m G n) :
    ((x.stage U).bill F m).seeds.Map D.paint.bill.seeds :=
  (i.seeds F.plainHead.eff).comp D.door

variable (w : x.Daywheel b j m F)

/-- Earlier abacus reprinted. Even its stamp batch is retained. -/
def reprint (_D : Deposit (n.station U G) (x.wide p n) P) :
    Abacus (x.machine n) P.Yaw (Probe.Line ℚ (F.daylot j).degree) :=
  (w.shift n).saddle ((x.scenery.stamp m F).transfer (x.machine n).R) F.rays

variable (i : (x.stage U).Includes F m G n)
private lemma past_skid (k : ((x.stage U).bill F m).Setup) :
    Playbill.Skid (M := x.machine m) (R := (x.machine n).R)
      ((x.stage U).bill F m) D.paint.bill 0 (D.pastDoor i) := by
  unfold pastDoor Hedge.Includes.seeds door Years.Painting.door
  erw [Graph.Map.box_comp]
  exact Playbill.skid 0 k i.slated _ (fun _ => rfl)

structure Retained (D : Deposit (n.station U G) (x.wide p n) P)
    (r : ℝ) (i : (x.stage U).Includes F m G n)
    (w : x.Daywheel b j m F) where
  old : ((x.stage U).bill F m).Stocked (F.light j)
  late : D.paint.bill.Stocked (G.light j)
  login : D.Across F m
  live : ∀ x, F.White x → P.ledger.heading.live x 0
  src : (w.base F).Valid ((x.stage U).bill F m) (F.window F) 1 (.id _)
  tgt : (D.reprint w).Valid D.paint.bill (north P.ledger.heading F.rays) r⁻¹ (D.pastDoor i)
  slider : Slider (M := x.machine m) (R := (x.machine n).R)
    ((x.stage U).bill F m) D.paint.bill 0 (D.pastDoor i) (w.base F) (D.reprint w)

namespace Retained
variable {w i} (l : D.Retained r i w)

def welcome (l : D.Retained r i w) : Welcome (M := x.machine m) (R := (x.machine n).R)
    ((x.stage U).bill F m) D.paint.bill 0 where
  src := fun _ _ _ => True
  tgt := (D.office.lease (n.station U G)).pass false
  login := l.login
  old := le_rfl
  new := le_rfl
  awake := Playbill.awake _
  live x _ h := l.live x h

def link (l : D.Retained r i w) :
    TillLink ((x.stage U).bill F m) D.paint.bill (D.pastDoor i) F.cone
      (P.dir.old.comp (F.route G)) r :=
  l.welcome.link l.slider l.src l.tgt l.old l.late F.window_covers
    (by rw [F.window_route, F.route_self]; exact .of_maps (fun _ h => h))
    (fun _ => by rw [north_route, north_plain, F.window_route, F.window_route, F.route_self]; rfl)

end Retained

/-- Horizontal retention across a records augmentation. Works even with a
specified earlier ready wheel; the earlier abacus as in bare replay.
Keeps its stamp and pencil (twinning across the revision). -/
theorem Fits.retain [DayLaw] [Forge.DialLaw] [LoginLaw] [DepositLaw]
    (h : D.Fits b j) (age : x.Age U b j d F m)
    (a : Theme.Records.Augment U F m G n r)
    {w : x.Daywheel b j m F} (ready : w.Ready U F) :
    Nonempty (D.Retained r (age.includes h.age.choose_spec a) w) := by
  have late := h.age.choose_spec
  let i := age.includes late a
  have k := age.polished.toStocked
  have old := ready.base_valid age
  have sa := h.daywheel a.face (age.shift late a ready (Face.daylot_ok a.face)) late.atMark
  have slider : Slider (M := x.machine m) (R := (x.machine n).R)
      ((x.stage U).bill F m) D.paint.bill 0 (D.pastDoor i) (w.base F) (D.reprint w) :=
    ⟨past_skid i k.toSetup, rfl, age.twin late a ready, sa.slider.tag⟩
  obtain ⟨L⟩ := (LoginLaw.logins ..).dawn h.served.dawn
  refine ⟨⟨k, h.served.polished.toStocked, pastLogin i.covers L, ?_, old, ?_, slider⟩⟩
  · exact fun x u => (h.welcome L).live x 0 (F.plain_live G a.face a.slots _ 0 u)
  · exact ⟨slider.placed (old.loaded k.toSetup)
      rfl (a.kit late.sound) (inv_pos.mpr a.pos) (a.scaled age late.sound),
      sa.paid.calibrated⟩

end Deposit
end OAI.NumberTheory.Langlands.LatticeModifications.Teller

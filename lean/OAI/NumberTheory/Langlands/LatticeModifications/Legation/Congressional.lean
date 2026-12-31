module

public import OAI.NumberTheory.Langlands.LatticeModifications.Conference
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Ecology.Warranty
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Motion
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Literal
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Race
import OAI.NumberTheory.Langlands.LatticeModifications.TiePull
import OAI.NumberTheory.Langlands.PassDown
import OAI.NumberTheory.Langlands.LatticeModifications.Tender.Swift
import OAI.NumberTheory.Langlands.LatticeModifications.MatureLot
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Allow

/-!
# Appointments by calendar meetings (proof)
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Legation

open Supply _root_.Filter Solo Tender ArithmeticIntersections Arith WireSys

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} {W' : WireSys B.N} [GenericKit.{0}] [VelocityKit.{0}]
  {D I J : Type} {U : UFrame I} {V : UFrame J}

lemma Hydra.meets {x : D → Row S W'} {f : Face}
    (h : Hydra x f) : Meets x f := by
  intro I U d hd
  filter_upwards [hd.on] with i hi A ha hs
  exact h _ _ _ ⟨hi.sub ha, hs⟩

private lemma can {x : D → Row S W'} [Finite D] {f : Face} (h : Meets x f)
    (hs : ∀ V : UFrame I, Supple (wallet x) V f)
    {d : Deck U} (hd : d.Under f) : Agenda.Can (agendas (wallet x)) d := by
  intro c hc hn
  have hu := hd.subset hc hn
  filter_upwards [h c hu, hu.on] with i g r
  refine ⟨fun a ha => ?_, fun a ha y hy b hb => ?_⟩
  · by_cases e : a.slots.card = 1
    · obtain ⟨m, hm⟩ := g a ha e
      exact ⟨m, pass_iff.mpr fun _ => pass_wallet.mpr hm⟩
    exact ⟨fun _ => default, pass_iff.mpr fun k => (e k).elim⟩
  · refine pass_iff.mpr fun e => hs _ a _ ⟨r.sub ha, e⟩ b (pass_iff.mp hb e) y ?_
    exact fun b hb k => pass_iff.mp (hy b hb) k

variable [HaveSun] [Wires.ExtensionKit.{0,0}] {W : Palace S}

namespace Pack

variable (p : Pack W D)

private lemma feeds_attends [RankQuotients.{0}] (h : p.Attends) (d : D) (b : U.Branch V) :
    Feeds (((p.pulp d).route I J).drop b) b p.face (wallet p.row)
      (actual (p.donor d).out (fun _ => p.t d)) := by
  have r : ((p.pulp d).route I J).Real b :=
    Fuze.real_emb (fun _ _ => p.turn d) b
  have lim : Terrain.Climate V p.face (fun _ => p.t d) (p.t d) :=
    (h.2 d).fits.legal.climate (.of_forall fun _ => rfl)
  intro A z rate x y pays pass
  apply (pays.passage (((p.pulp d).route I J).pays b x) r.falls lim rate.toOn).mpr
  exact fun n => b.tendsto.eventually ((pass n).mono fun _ a => a d)

private lemma supple [W.Prepared] {c : Census} [Finite D] (e : W.Ecology c)
    (h : p.Attends) (U : UFrame I) : Supple (wallet p.row) U p.face := by
  refine Supple.of_forall ?_ (fun _ _ _ _ => pass_wallet)
  intro d
  have lim : Terrain.Climate U p.face (fun _ => p.t d) (p.t d) :=
    (h.2 d).fits.legal.climate (.of_forall fun _ => rfl)
  have w := e.warranty (W := W) _ (p.donor d).strong (p.donor d).e (p.donor d).l
  exact (w.ripe lim (h.2 d).fits).supple.pull_emb (fun _ => p.turn d)

private lemma agent [RankQuotients.{0}] [W.Prepared] {c : Census} [Finite D]
    (e : W.Ecology c) (h : p.Attends) (d : D) : (p.pulp d).Viable where
  toFits := h.2 d
  can hd := can h.1 (p.supple e h) hd
  passage b _ hd := passage_of_feeds
    (p := wallet p.row) (q := actual (p.donor d).out (fun _ => p.t d))
    (k := ((p.pulp d).route _ _).drop b)
    rfl rfl hd (fun _ => .of_forall fun _ => p.feeds_attends h d _)

private lemma recover [Finite D] (v : ∀ k, (p.pulp k).Viable) : p.Attends := by
  refine ⟨?_, fun k => (v k).toFits⟩
  intro I U d hd
  cases isEmpty_or_nonempty D
  · exact .of_forall fun i A _ _ => ⟨fun _ => ⊥, isEmptyElim⟩
  · let k := Classical.ofNonempty (α := D)
    have g : Agenda.Can (agendas (wallet p.row)) d := (v k).can hd
    filter_upwards [g d le_rfl hd.nonempty] with i hi A ha h1
    obtain ⟨m, hm⟩ := hi.pass A ha
    exact ⟨m, pass_wallet.mp (pass_iff.mp hm h1)⟩

end Pack

variable [Theme.GrowLaw]

set_option backward.isDefEq.respectTransparency.types false in
private lemma lift {P : Pulp W} (v : P.Viable) (x : Seat W)
    (turn : D → x.sys.Emb P.out.sys) (e : P.seat.sys.Emb x.sys)
    (h : ∀ a X (c : P.seat.sys.pred X), turn a (e c) = P.turn c) :
    (P.conclave x turn).Attends := by
  refine ⟨?_, fun k => ⟨v.nonempty, v.fits, rfl, v.displacement⟩⟩
  intro I U d hd
  obtain ⟨m, ok, _⟩ := Theme.GrowLaw.extend hd.valid hd.nonempty (v.can hd) ∅ (by simp) (by simp)
  filter_upwards [hd.valid.race, ok.checks d le_rfl hd.nonempty,
    v.passage (.id U) hd d le_rfl hd.nonempty] with i r chk sends A ha a1
  let z := fun j => (d.tray j).badgeZoom
  refine ⟨fun j => e (m.plan j (lot A z j)), fun k => ?_⟩
  change Pass (actual P.out (fun _ => P.t)) (d.epoch.inn i) A z
    (fun j => turn k (e (m.plan j (lot A z j))))
  simp only [h]
  have checks := sends m (P.project m) (Eventually.of_forall fun _ => P.project_on m U _ _) chk
  have ie : (UFrame.Branch.id U).after (d.epoch.inn i) = d.epoch.inn i := by
    simp [UFrame.Branch.after, UFrame.Branch.id]
    rw [show (d.epoch.inn i).ultra.bind pure = _ from bind_pure _]
  rw [ie] at checks
  have z_eq : (fun j => (d.tray j).sigils) =ᶠ[(d.epoch.inn i).f] lot (d.tray i).badges z := by
    filter_upwards [r.sync] with j hj
    unfold Tray.sigils lot
    rw [hj.badges]
  exact (checks_iff (p := actual P.out (fun _ => P.t)) z_eq
    (P.project m).plan).mp checks A ha a1

theorem congress [W.Prepared] [RankQuotients.{0}] {c : Census}
    (e : W.Ecology c) : Congress W where
  attends_iff p := ⟨p.agent e, p.recover⟩
  lifts v x := lift v x

end OAI.NumberTheory.Langlands.LatticeModifications.Legation

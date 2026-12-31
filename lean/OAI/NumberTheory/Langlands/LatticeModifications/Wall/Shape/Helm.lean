module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Nest
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ShipChart
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tailwind
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Transom

/-!
Turning the till.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R) {u l : ℕ∞} {A : R.Alg}

open uBranch _root_.OAI.NumberTheory.Langlands.Witt
open isoJet hiding pt

private lemma arrow_perfect [PerfectRing A R.p] {n : ℕ} (z : R.tt n A) :
    (teich.arrow _ _ _ _ _ u).app z = (isoJet.reverse ..).app (wjet u (teich.emitGauge z)) := by
  have h : (ghostGauge.ofJet ..).app ((teich.emit _ _ _ _ _ ⊤).app z) =
      ghostGauge.pt (Gauge.map (algebraMap _ _) (teich.emitGauge z)) := by
    -- as in Socket.swing_perfect
    simp only [ghostGauge.ofJet_pt]
    refine congrArg ghostGauge.pt (funext fun i => Units.ext (Matrix.ext fun _ _ => ?_))
    exact Ghost.ofJet_of _
  simp only [teich.arrow,(ghostGauge.isHom_ofJet ..).inv,h]
  rw [← Lats.pt_std,← map_inv,ofGauge_pt,wjet,reverse_pt,Lats.gauge_witt_std]

lemma arrow_feed [PerfectRing A R.p] {n : ℕ} (z : R.knob n A) (i : R.I) :
    (teich.arrow _ _ _ _ _ u).app ((R.feed n).app z i) =
      (R.taxi u).inv.app (Pilot.signal u (tune z)) i := by
  rw [arrow_perfect,Window.emit_feed,← map_wjet]; rfl

variable {a t m : ℕ} {w : pt R.k ⟶ S.poles}

def bow (t m : ℕ) (w : pt R.k ⟶ S.poles) : S.ship t m w ⟶ S.trim m :=
  pb.snd ..

lemma stand_slot (D : S.ship t m w A) (i) :
    (project ..).app ((S.berths t m w).app D i).val.1 =
      (S.slot m i).app ((S.seat m).app ((S.bow t m w).app D)) :=
  congrArg ((S.slot m i).app) D.property

lemma stand_aux (D : S.ship t m w A) :
    ((S.seat m).app ((S.bow t m w).app D)).2 = (w.app ()).2 :=
  (congrArg Prod.snd D.property.symm).trans (congrArg Prod.snd D.val.1.property)

variable (r : S.PortRange a t m) (hw : S.WithinCores w a) (d : pt R.k ⟶ S.ship t m w)

def tiller : R.knob m ⟶ S.ship t m w :=
  R.feed m ≫ S.till r hw d

lemma tiller_catches [PerfectRing A R.p] (z : R.knob m A) :
    catches ((S.bow t m w).app (d.app ())) z
      ((S.bow t m w).app ((S.tiller r hw d).app z)) := by
  let D : S.ship t m w A := d.app ()
  let Y := (S.tiller r hw d).app z
  let p (D' : S.ship t m w A) := (S.seat m).app ((S.bow t m w).app D')
  let g := Pilot.signal (S.throttle m) (tune z)
  have e : _ = (S.foot m).app (p D) :=
    (Pilot.edge (S.throttle m) (tune z)).inv.1.trans ((S.bow t m w).app D).property.symm
  have v : p Y = (S.steer m).act _ (p D) e := by
    apply Prod.ext
    · funext i
      have f : (S.berths t m w).app Y i =
          turn (r i) (hw.polePart i) ((R.feed m).app z i) ((S.berths t m w).app D i) :=
        congrArg (fun k => k.app ((R.feed m).app z) i) (S.till_berths r hw d)
      refine (S.stand_slot Y i).symm.trans ?_
      rw [f, turn_move _ _ (S.room m i), project_move]
      exact (S.turnAct m i).act_congr (arrow_feed z i) (S.stand_slot D i)
    · exact (S.stand_aux Y).trans (S.stand_aux D).symm
  unfold catches
  refine Eq.trans ((S.steer m).act_congr rfl v)
    (((S.steer m).act_comp _ g (p D) (GD.tgt_inv _ _) e).symm.trans ?_)
  refine Eq.trans ((S.steer m).act_congr ?_ rfl) ((S.steer m).act_id _ (p D) (GD.src_id _ _))
  rw [GD.inv_comp,← e, GD.src_inv]

lemma still_feed : R.still m ≫ R.feed m = R.wheelZero m := by
  apply pi.hom_ext
  intro i
  have : IsPerfect R.p (pt R.k) := ⟨fun _ => ⟨fun _ _ _ => rfl,fun _ => ⟨(),rfl⟩⟩⟩
  apply perfection.hom_ext
  refine Eq.trans ?_ (teich.origin_proj ..).symm
  exact Space.hom_ext fun A a => Subtype.ext (Prod.ext rfl ((R.feed_proj ((R.still m).app a) i).trans
    (funext fun _ => map_zero (core.proj R.p A).hom)))

lemma still_tiller : R.still m ≫ S.tiller r hw d = d := by
  rw [tiller,← Category.assoc,still_feed,wheelZero_till]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

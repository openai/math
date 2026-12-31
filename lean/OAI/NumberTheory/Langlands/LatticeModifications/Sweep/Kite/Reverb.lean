module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Kite.Tone
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Undertone
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Spindle
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic

/-!
# Tone through both edges
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

namespace Kite
open Probe Cache
variable {M : Type} {X Y : Dial} {d : ℕ}
open Lab
variable [PricingAPI] [RoofLaw] {k : Kite M X Y}

omit [PricingAPI] in
private def pushArm {C : DGCat.{0}} (p : k.x.Rod d) (v : X.C.Obj) (f : Y.C ⟶ C) :
    (pipe d f).obj ((k.line p).tgt.h.obj v) ≅
    (p.arm.pre C).obj ((f.rep.post _).h.obj (k.rack.S.tgt.h.obj v)) :=
  (pipe d f).h.mapIso (Row.tgtIso (lineEval k p v)) ≪≫
    (pivotIso f p.arm.barMap).app (k.rack.S.tgt.h.obj v)

variable [ComparisonAPI] [BUP.Law]


private lemma tone_eq {C : DGCat.{0}} [Stable C]
    (p : k.x.Rod d) (v : X.C.Obj) (z w : ℍ)
    (R : Drum C) {f : Y.C ⟶ C} (h : (Y.price w).Display R.P f.h) :
    k.tone p v z w = (R.sound d z).fare
      ((p.arm.pre C).obj ((f.rep.post _).h.obj (k.rack.S.tgt.h.obj v))) :=
  (loft_eq R (DMap.shows_one.mpr h) d z _).trans (Price.fare_iso _ (pushArm p v f))

variable [Test.PianoLaw] [Test.TariffLaw]

lemma Ready.tone (h : k.Ready d) (p q : k.x.Rod d) (v : X.C.Obj) :
    k.tone p v = k.tone q v := by
  funext z w
  obtain ⟨s⟩ := h.y.rod
  have f := h.y.truePrice _ s w
  let R := k.drum.loop d w
  obtain ⟨_,r⟩ := h.x.rich
  have e (p : k.x.Rod d) :=
    p.display r ⟨_,R.full⟩ (here_mem z) (h.x.interior z)
      (h := (r.priced R.full).feasible)
  rw [tone_eq p v z w R f,tone_eq q v z w R f]
  exact (fare_display (e p) _).symm.trans (fare_display (e q) _)


variable [VerticalAPI] [RFAPI] [Test.RFLaw]

omit [ComparisonAPI] [BUP.Law] [VerticalAPI] [RFAPI] [Test.PianoLaw] in
private lemma tapFare {C : DGCat.{0}} [Stable C] (R : Drum C)
    (h : k.Ready d) (p : k.x.Rod d) {x} {b : k.u.Packet}
    (t : k.x.Tuned b x) (v : (k.u.Rep C).Obj) :
    R.P.fare ((tap d C x).obj ((p.arm.pre C).obj v)) = R.P.fare ((k.u.atPacket C b).obj v) := by
  have e : (vert C (corner (one d) (pt x))).comp (p.arm.pre C) =
      k.u.atPacket C (k.x.wave p x) := by
    have := congrArg (fun a => vert C (K := k.u.T.bar) a) (p.arm_ob (pt x))
    exact Eq.trans (p.arm.barMap.vert_pull C _) this
  have m := k.x.tuned p x
  rw [← edge_fare R h.x.rich m.1 t.1 (m.2.trans t.2.symm), ← e]
  rfl

lemma Ready.glow (h : k.Ready d) (p : k.x.Rod d) {x} {b : k.u.Packet}
    (t : k.x.Tuned b x) (v : X.C.Obj) (w) :
    Afterglow d (fun n => k.tone p v (fade x n) w)
      ((Y.price w).fare ((k.rack.SAt b).tgt.h.obj v)) := by
  obtain ⟨s⟩ := h.y.rod
  have f := h.y.truePrice _ s w
  let R := k.drum.loop d w
  simp_rw [fun z => tone_eq p v z w R f]


  let F := (k.y.sonar k.drum s).see.rep
  let v' := (F.post _).h.obj (k.rack.S.tgt.h.obj v)
  have g := R.glow ((p.arm.pre _).obj v') x
  erw [tapFare R h p t] at g
  have j : (k.rack.SAt b).tgt.h.obj v ≅
      (k.u.atPacket Y.C b).obj (k.rack.S.tgt.h.obj v) :=
    Row.tgtIso (postStrictEval k.rack.S v (k.u.atPacket Y.C b))
  rw [Price.fare_iso _ j,fare_display f]
  exact g

lemma Ready.glowSide (h : k.Ready d) (p q : k.x.Rod d) {y} {b : k.v.Packet}
    (t : k.y.Tuned b y) (v : X.C.Obj) (z) :
    Afterglow d (fun n => k.tone p v z (fade y n))
      ((k.drum.sound d z).fare ((k.fixY q b).obj v)) := by
  rw [h.tone p q v]
  exact h.y.listen_glow ((k.line q).tgt.h.obj v) z t

end Kite
end OAI.NumberTheory.Langlands.LatticeModifications.Sweep

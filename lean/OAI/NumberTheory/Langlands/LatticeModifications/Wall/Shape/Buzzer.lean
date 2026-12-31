module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Roll
public import OAI.NumberTheory.Langlands.LatticeModifications.Residual

/-!
# Equivariance of the raw-to-trim bridge
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R) {m l : ℕ∞} {A : R.Alg}

open Pilot Race
variable {S}
variable (hl : 0 < l)

@[no_expose]
def buzzer (hl : 0 < l) (a : (S.gd l).arr A) : (R.taxi l).arr A :=
  signal l (token_surj hl a.actor a.fits).choose.pilot

lemma buzzer_eq (a : (S.gd l).arr A) (r : S.Race A)
    (e : token l r = a.actor) : buzzer hl a = signal l r.pilot :=
  signal_congr (pilot_trunc le_rfl ((token_surj hl a.actor a.fits).choose_spec.trans e.symm))

lemma buzzer_edge (a : (S.gd l).arr A) :
    (R.taxi l).Edge (buzzer hl a) (R.standard.app ()) (R.standard.app ()) :=
  edge ..

lemma map_buzzer {B : R.Alg} (f : A ⟶ B) (a : (S.gd l).arr A) :
    (R.taxi l).arr.map f (buzzer hl a) = buzzer hl ((S.gd l).arr.map f a) := by
  obtain ⟨r,hr⟩ := token_surj hl a.actor a.fits
  rw [buzzer_eq _ _ _ hr,map_signal]
  refine (buzzer_eq _ _ (Race.map f r) ?_).symm
  rw [← map_token,hr]; rfl

lemma buzzer_comp (a b : (S.gd l).arr A) (e) :
    buzzer hl ((S.gd l).comp a b e) =
      (R.taxi l).comp (buzzer hl a) (buzzer hl b)
        ((buzzer_edge ..).link (buzzer_edge ..)) := by
  obtain ⟨r,hr⟩ := token_surj hl a.actor a.fits
  obtain ⟨s,hs⟩ := token_surj hl b.actor b.fits
  rw [buzzer_eq _ _ (s*r) (by rw [map_mul,hr,hs]; rfl)]
  change signal l (s.pilot*r.pilot) = _
  rw [← comp_signal _ _ _ ((edge ..).link (edge ..))]
  congr 1
  · exact (buzzer_eq _ _ _ hr).symm
  · exact (buzzer_eq _ _ _ hs).symm

variable (S)

def buzzerMap (hl : 0 < l) :
    (S.gd l).Map (R.taxi l) (toPt _ ≫ R.standard) where
  arr := ⟨buzzer hl, fun _ _ => (map_buzzer ..).symm⟩
  src _ := (buzzer_edge ..).src
  tgt _ := (buzzer_edge ..).tgt
  comp _ _ _ := buzzer_comp ..

variable {S} (h : S.Fits m l)

def ringMap (S : Shape R) (h : S.Fits m l) :=
  (S.buzzerMap h.right_pos).trans (R.short h.spare)

lemma ringReady (a : (S.gd l).arr A) :
    (R.taxi _).src.app ((S.ringMap h).arr.app a) =
      (S.foot m).app ((S.run h).app ((S.gd l).src.app a)) := by
  rw [GD.Map.src,run_foot_app]; rfl

lemma ring_eq (a : (S.gd l).arr A) (r : S.Race A)
    (e : token l r = a.actor) :
    (S.ringMap h).arr.app a = signal _ r.pilot := by
  change (R.short h.spare).arr.app (buzzer h.right_pos a) = _
  rw [buzzer_eq _ _ _ e,short_signal]

namespace Race

def arrow (l) (r : S.Race A) (x : S.FullMat A) : (S.gd l).arr A :=
  ⟨jet l x,token l r,fits l r⟩

lemma arrow_surj (hl : 0 < l) (a : (S.gd l).arr A) :
    ∃ (r : S.Race A) (x : S.FullMat A), arrow l r x = a := by
  obtain ⟨r,hr⟩ := token_surj hl a.actor a.fits
  obtain ⟨x,hx⟩ := jet_surj hl a.src
  exact ⟨r,x,Reframe.Arrow.ext hx hr⟩

lemma target (l) (r : S.Race A) (x : S.FullMat A) :
    (S.gd l).tgt.app (arrow l r x) = jet l (r.drive x) :=
  Voucher.act (Voucher.drive ..)

end Race

lemma ringRide (a : (S.gd l).arr A) :
    (S.steer m).act _ _ (ringReady h a) = (S.run h).app ((S.gd l).tgt.app a) := by
  obtain ⟨r,x,rfl⟩ := arrow_surj h.right_pos a
  rw [target]
  refine Eq.trans ?_ (ride h (Aligns.aligned (Voucher.drive m x r)) ?_)
  · exact (S.steer m).act_congr (ring_eq h _ r rfl) rfl
  · rw [run_foot_app]; exact (edge ..).src

variable (S)

def runMap (h : S.Fits m l) : (S.gd l).Map (S.traffic m) (S.run h) where
  arr := pb.lift (S.ringMap h).arr ((S.gd l).src ≫ S.run h)
    (Space.hom_ext (fun _ a => ringReady h a))
  src _ := rfl
  tgt _ := ringRide ..
  comp _ _ _ := Subtype.ext (Prod.ext ((S.ringMap h).comp ..)
    (congrArg ((S.run h).app) ((S.gd l).src_comp ..)))

def bridgeMap (h : S.Fits m l) : (S.gd l).Map (S.street m) (S.bridge h) :=
  (S.runMap h).lift _ rfl

lemma run_bell (a : (S.gd l).arr A) :
    (S.bell m).app ((S.runMap h).arr.app a) = (S.ringMap h).arr.app a := rfl

lemma bridge_horn (a : (S.gd l).arr A) :
    (S.horn m).app ((S.bridgeMap h).arr.app a) = (S.ringMap h).arr.app a := rfl

variable {m' l' : ℕ∞}

lemma cross_bridge_arr (h : S.Fits m l) (h' : S.Fits m' l') (hm : m ≤ m') (hl : l ≤ l') :
    (S.bridgeMap h').arr ≫ (S.lowerTrimMap hm).arr =
    (S.forgetMap hl).arr ≫ (S.bridgeMap h).arr := by
  apply Space.hom_ext
  intro A a
  rw [comp_app,comp_app]
  refine S.street_ext ?_ ?_
  · rw [GD.Map.src,GD.Map.src,GD.Map.src,GD.Map.src, ← comp_app,cross_bridge h h' hm hl]; rfl
  · obtain ⟨r,hr⟩ := token_surj h'.right_pos a.actor a.fits
    rw [lowerTrim_horn,bridge_horn,bridge_horn,ring_eq _ _ _ hr,short_signal,ring_eq _ _ r]
    rw [← lower_token _ hl,hr]; rfl

lemma cross_run_arr (h : S.Fits m l) (h' : S.Fits m' l') (hm : m ≤ m') (hl : l ≤ l') :
    (S.runMap h').arr ≫ (S.descendTrimMap hm).arr =
    (S.forgetMap hl).arr ≫ (S.runMap h).arr :=
  show _ from congrArg (· ≫ (S.seatMap m).arr) (S.cross_bridge_arr h h' hm hl)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

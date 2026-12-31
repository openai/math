module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Buzzer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tidy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tar

/-!
# The finite precision key

After replacing the raw actor groupoid by the bigger groupoid on all arrows
seen on trim, there is still a map to the raw groupoid after lowering level.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R) {m l : ℕ∞} {A : R.Alg}

open Pilot Race

abbrev curb (h : S.Fits m l) :=
  (S.street m).restrict (S.bridge h)

def widen (h : S.Fits m l) : (S.gd l).Map (S.curb h) (𝟙 _) :=
  (S.bridgeMap h).lift _ (Category.id_comp _)

def curbMap (h : S.Fits m l) : (S.curb h).Map (S.street m) (S.bridge h) :=
  (S.street m).restrictMap _

def wire (h : S.Fits m l) :=
  (S.curbMap h).trans ((S.seatMap m).trans (S.steer m).map)

variable {S} {h : S.Fits m l}

lemma wire_edge (a : (S.curb h).arr A) :
    (R.taxi _).Edge ((S.wire h).arr.app a) (R.standard.app ()) (R.standard.app ()) :=
  ⟨((S.wire h).src a).trans (run_foot_app h _),((S.wire h).tgt a).trans (run_foot_app h _)⟩

structure Talon (a : (S.curb h).arr A)
    (x y : S.FullMat A) (g : Pilot R A) (r : S.Race A) : Prop where
  left : jet l x = a.left
  right : jet l y = a.right
  wire : signal _ g = (S.wire h).arr.app a
  book : Voucher m x y g r

namespace Talon

variable {a b : (S.curb h).arr A} {x y z : S.FullMat A} {g p : Pilot R A} {r s : S.Race A}

/-- Existence, prescribing lifts of the input matrices. -/
lemma provide [PerfectRing A R.p] (hx : jet l x = a.left) (hy : jet l y = a.right) :
    ∃ g r, Talon a x y g r := by
  obtain ⟨g,hg⟩ := exists_signal (h.pos.trans_le S.le_throttle) (wire_edge a)
  let f := (S.curbMap h).trans (S.seatMap m)
  obtain ⟨r,hr⟩ := (aligned_of_ride h (x:=x) (y:=y) (g:=g)
    (e := (edge _ _).src.trans (run_foot_app h _).symm)
    (by
      refine Eq.trans ((S.steer m).act_congr (b := (f.arr.app a).val.1)
        (y := (f.arr.app a).val.2) (h' := (f.arr.app a).property) hg ?_) ?_
      · rw [hx]; exact (f.src a).symm
      · rw [hy]; exact f.tgt a)).exists
  exact ⟨g,r,hx,hy,hg,hr⟩

lemma get [PerfectRing A R.p] (a : (S.curb h).arr A) :
    ∃ x y g r, Talon a x y g r :=
  let ⟨x,hx⟩ := jet_surj h.right_pos a.left
  let ⟨y,hy⟩ := jet_surj h.right_pos a.right
  ⟨x,y,provide hx hy⟩

lemma unique [PerfectRing A R.p] {u v}
    (t : Talon a x y g r) (w : Talon a u v p s) :
    token m r = token m s :=
  Voucher.unique t.book w.book h.spare
    (t.left.trans w.left.symm) (t.right.trans w.right.symm)
    (trunc (t.wire.trans w.wire.symm))

lemma widen (h : S.Fits m l) (x : S.FullMat A) (r : S.Race A) :
    Talon ((S.widen h).arr.app (arrow l r x)) x (r.drive x) r.pilot r :=
  ⟨rfl,(target ..).symm,(ring_eq h (arrow l r x) r rfl).symm,Voucher.drive ..⟩

lemma map {B : R.Alg} (t : Talon a x y g r) (f : A ⟶ B) :
    Talon ((S.curb h).arr.map f a)
      (Matrices.map (wmap f) x) (Matrices.map (wmap f) y)
      (Pilot.map f g) (Race.map f r) where
  left := by rw [← map_jet,t.left]; rfl
  right := by rw [← map_jet,t.right]; rfl
  wire := by rw [← map_signal,t.wire,Hom.naturality]
  book := Voucher.map t.book f

lemma comp (t : Talon a x y g r) (w : Talon b y z p s) (e) :
    Talon ((S.curb h).comp a b e) x z (p*g) (s*r) where
  left := t.left
  right := w.right
  wire := by
    rw [← comp_signal _ _ _ ((edge ..).link (edge ..)),GD.Map.comp]
    congr 1
    · exact t.wire
    · exact w.wire
  book := Voucher.mul w.book t.book

end Talon

private lemma hasCode [PerfectRing A R.p] (a : (S.curb h).arr A) :
    ∃ c : (S.gd m).arr A,
      c.src = (S.forget h.le).app a.left ∧
      (S.gd m).tgt.app c = (S.forget h.le).app a.right ∧
      ∀ x y g r, Talon a x y g r → c.actor = token m r := by
  obtain ⟨x,y,g,r,t⟩ := Talon.get a
  rw [← t.left,← t.right,forgetJet,forgetJet]
  exact ⟨arrow m r x,rfl,Voucher.act t.book,fun _ _ _ _ w => t.unique w⟩

variable (S)
private def service (h : S.Fits m l) :
    GD.Permit R.p (S.curb h) (S.gd m) (S.forget h.le) where
  push a := (hasCode a).choose
  src a := (hasCode a).choose_spec.1
  tgt a := (hasCode a).choose_spec.2.1
  map f a := by
    apply Reframe.Arrow.ext
    · change _ = (S.atlas m).map f (hasCode a).choose.src
      rw [(hasCode _).choose_spec.1,(hasCode _).choose_spec.1,← Hom.naturality]; rfl
    · obtain ⟨_,_,_,_,t⟩ := Talon.get a
      change _ = Actor.map f (hasCode a).choose.actor
      rw [(hasCode a).choose_spec.2.2 _ _ _ _ t,map_token]
      exact (hasCode _).choose_spec.2.2 _ _ _ _ (t.map f)
  comp a b e := by
    apply Reframe.Arrow.ext
    · change _ = (hasCode a).choose.src
      rw [(hasCode _).choose_spec.1,(hasCode _).choose_spec.1]; rfl
    · obtain ⟨x,y,g,r,t⟩ := Talon.get a
      obtain ⟨z,hz⟩ := jet_surj h.right_pos b.right
      obtain ⟨p,s,w⟩ := Talon.provide (a:=b) (t.right.trans e) hz
      change _ = (hasCode b).choose.actor * (hasCode a).choose.actor
      rw [(hasCode b).choose_spec.2.2 _ _ _ _ w,(hasCode a).choose_spec.2.2 _ _ _ _ t,← map_mul]
      exact (hasCode _).choose_spec.2.2 _ _ _ _ (t.comp w e)

variable [S.Tidy]

@[no_expose]
def key (h : S.Fits m l) : (S.curb h).Map (S.gd m) (S.forget h.le) :=
  (service S h).issue

variable {S}

lemma Talon.key_actor [PerfectRing A R.p] {a : (S.curb h).arr A}
    {x y g r} (t : Talon a x y g r) :
    ((S.key h).arr.app a).actor = token m r := by
  rw [key,GD.Permit.issue_app]
  exact (hasCode a).choose_spec.2.2 _ _ _ _ t

lemma widen_key (h : S.Fits m l) :
    (S.widen h).arr ≫ (S.key h).arr = (S.forgetMap h.le).arr := by
  apply PerfectLocal.hom_ext R.p
  intro A _ a
  rw [comp_app]
  apply Reframe.Arrow.ext
  · exact (S.key h).src _
  · obtain ⟨r,x,rfl⟩ := arrow_surj h.right_pos a
    exact ((Talon.widen h x r).key_actor).trans (lower_token ..).symm

lemma key_buzzer (h : S.Fits m l) :
    (S.key h).arr ≫ (S.buzzerMap h.pos).arr =
      (S.wire h).arr ≫ (R.short S.le_throttle).arr := by
  apply PerfectLocal.hom_ext R.p
  intro A _ a
  obtain ⟨x,y,g,r,t⟩ := Talon.get a
  rw [comp_app,comp_app,← t.wire,short_signal]
  exact (buzzer_eq h.pos _ r t.key_actor.symm).trans (signal_congr t.book.final)

lemma key_bridge {n : ℕ∞} (h : S.Fits m l) (h' : S.Fits n m) :
    (S.key h).arr ≫ (S.bridgeMap h').arr =
      (S.curbMap h).arr ≫ (S.lowerTrimMap h'.le).arr := by
  apply PerfectLocal.hom_ext R.p
  intro A _ a
  rw [comp_app,comp_app]
  apply S.street_ext
  · rw [GD.Map.src,GD.Map.src,GD.Map.src,GD.Map.src]
    rw [← comp_app,← cross_bridge h' h h'.le h.le]; rfl
  · obtain ⟨x,y,g,r,t⟩ := Talon.get a
    rw [bridge_horn,lowerTrim_horn]
    change _ = (R.short _).arr.app ((S.wire h).arr.app a)
    rw [ring_eq _ _ _ t.key_actor.symm,← t.wire,short_signal]
    exact signal_congr (fun i => Profile.Baton.trunc_mono (t.book.final i) h'.spare)

section Lower
variable {m' l' : ℕ∞} (h : S.Fits m l) (h' : S.Fits m' l') (hm : m ≤ m') (hl : l ≤ l')

def curbLower (h : S.Fits m l) (h' : S.Fits m' l') (hm : m ≤ m') (hl : l ≤ l') :
    (S.curb h').Map (S.curb h) (S.forget hl) :=
  ((S.curbMap h').trans (S.lowerTrimMap hm)).lift _ (cross_bridge h h' hm hl).symm

omit [S.Tidy] in
lemma Talon.lower {a : (S.curb h').arr A} {x y g r} (t : Talon a x y g r) :
    Talon ((curbLower h h' hm hl).arr.app a) x y g r where
  left := (forgetJet hl x).symm.trans (congrArg _ t.left)
  right := (forgetJet hl y).symm.trans (congrArg _ t.right)
  wire := by
    change _ = (S.horn m).app ((S.lowerTrimMap hm).arr.app a.val)
    rw [lowerTrim_horn, ← short_signal (S.throttle_mono hm), t.wire]; rfl
  book := ⟨t.book.sends,fun i => Profile.Baton.trunc_mono (t.book.final i) hm⟩

lemma cross_key :
    (curbLower h h' hm hl).arr ≫ (S.key h).arr =
      (S.key h').arr ≫ (S.forgetMap hm).arr := by
  apply PerfectLocal.hom_ext R.p
  intro A _ a
  obtain ⟨x,y,g,r,t⟩ := Talon.get a
  rw [comp_app,comp_app]
  apply Reframe.Arrow.ext
  · change (S.gd m).src.app ((S.key h).arr.app _) =
      (S.gd m).src.app ((S.forgetMap hm).arr.app _)
    rw [GD.Map.src,GD.Map.src,GD.Map.src,GD.Map.src,forget_forget,forget_forget]
  · rw [(t.lower ..).key_actor]
    change _ = Actor.lower hm ((S.key h').arr.app a).actor
    rw [t.key_actor,lower_token]

end Lower

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

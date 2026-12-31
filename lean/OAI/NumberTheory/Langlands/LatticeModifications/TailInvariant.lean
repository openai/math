module

public import OAI.NumberTheory.Langlands.LatticeModifications.Remark
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Tuned
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusConcert
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic

/-!
# Invariance of cuts under remarking
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

open Matrix MGL FieldSetup Compression

namespace FieldSetup.Scope.Quake

variable {q : l.Quake} {s : Bool}

lemma Pair.site_remark (x : q.Pair) (j : l.J) (s) :
    (x.remark j).site s = (x.site s).window (1,j⁻¹,1) := by
  let := l.action
  apply Site.ext
  · change q.shift j _ = q.shift j⁻¹⁻¹ _
    rw [inv_inv]; rfl
  · change MulOpposite.op j⁻¹ • x.label =
      (1 : MGL S.n (Adele F))⁻¹ • (MulOpposite.op j⁻¹ • ((Offset.adel 1)⁻¹ • x.label))
    simp

structure Pair.InFilm (x y : q.Pair) : Prop where
  pane (s : Bool) : ∃ w : l.Window, w.1 = 1 ∧ y.site s = (x.site s).window w

lemma Pair.inFilm_blur {x y : q.Pair}
    (strings : y.string = x.string)
    (lab : ∃ k, y.label = l.geometry.blur x.label k) :
    x.InFilm y := by
  let := l.action
  obtain ⟨k,hk⟩ := lab
  refine ⟨fun s => ⟨(1,1,k),rfl,?_⟩⟩
  apply Site.ext
  · change y.string s = q.shift (1 : l.J)⁻¹ (x.string s)
    rw [strings,inv_one]
    simp
  · change y.label = l.geometry.blur
      (MulOpposite.op (1 : l.J) • ((Offset.adel 1)⁻¹ • x.label)) k
    simpa using hk

lemma Pair.InFilm.offset [HaveTrajectory] {x y : q.Pair} (h : x.InFilm y) (s)
    (g : Offset S.n F) (d : S.Dial) (b : Option S.clock.Aux) (t : ℝ) :
    (((y.site s).offset g).path d b t).Fully
      (((x.site s).offset g).path d b t) 1 := by
  obtain ⟨w,hw,e⟩ := h.pane s
  rw [e]
  have walk := (l.detection.window (x.site s) w d b t).symm
  have move := l.kinematics.offset (x.site s) g d b t
  have redo := (l.kinematics.offset ((x.site s).window w) g d b t).symm
  simpa [hw] using redo.trans (walk.trans move)

lemma Site.sane_of_ordered [HaveKinematics] (x : q.Site s) {t}
    (o : Ordered p q.shape s t) (m : Micro) (k : m.Leaf) (r : S.chassis.Row m k) :
    (x.songs t m k r).Sane :=
  l.kinematics.sane x.realized (l.kinematics.sorted (subset_closure o) _).toReady ..

end FieldSetup.Scope.Quake

structure Venue.Pose.InFilm {v : Venue l y} {Z : Finset ℕ} (X Y : v.Pose Z) : Prop where
  pair (i) : (X.pair i).InFilm (Y.pair i)
  offset : Y.offset = X.offset

open scoped Ac

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {v : Venue l y} {Z : Finset ℕ}
variable [HaveTrajectory] [ShellAPI]

open RateAtlas.Family
namespace Vox

lemma vibe_inFilm (h : D.choir.Valid)
    {X Y : v.Pose Z} (e : X.InFilm Y) (s : Schedule S.clock)
    (b : Badge) (hb : b.slot ∈ Z) (m : Micro) (k : m.Leaf)
    (o : Ordered p (y b.slot) (s.side b.col) (s.color b.col)) :
    D.vibe (Y.songs s b hb m k) = D.vibe (X.songs s b hb m k) := by
  unfold Vox.vibe Choir.vibe
  apply congrArg _
  funext r
  apply congrArg (fun u => beamTens u _)
  refine h.sing_eq _
    (S.chassis.msg_valid ..)
    ((Y.site s b hb).sane_of_ordered o m k r)
    ((X.site s b hb).sane_of_ordered o m k r)
    ?_
  unfold Venue.Pose.songs Venue.Pose.site Scope.Quake.Site.songs
  rw [e.offset]
  exact (e.pair ⟨_,hb⟩).offset (s.side b.col) (X.offset b) _ _ _

lemma panelCut_inFilm
    (h : D.choir.Valid) (x m P) (s : Schedule S.clock)
    {X Y : v.Pose Z} (a : Sigils) (e : X.InFilm Y)
    (o : ∀ i ∈ a, Ordered p (y i.1.slot) (s.side i.1.col) (s.color i.1.col)) :
    D.panelCut x m P s Y a = D.panelCut x m P s X a := by
  apply Weaver.tuck_congr
  intro i hi
  unfold signalCut
  split_ifs with hm
  · apply Weaver.tuck_congr
    intro k _
    unfold leaf signal
    rw [vibe_inFilm h e s _ hm _ _ (o i hi)]
  · rfl

end Vox

lemma Station.cut_inFilm {I : Type*} (r : Station I l y)
    (h : D.choir.Valid) (P : Reserve) (A : Badges) (i : I)
    (st : (r.s i).Strict p (fun z => (y z).order) A)
    {X Y : r.poses A i} (e : X.InFilm Y) :
    r.cut D P A i Y = r.cut D P A i X :=
  Vox.panelCut_inFilm h _ _ _ _ _ e (fun _ hw => st _ (Badges.mem_withZoom.mp hw).1)

lemma Station.cut_remark {I : Type*} (r : Station I l y)
    (h : D.choir.Valid) (P : Reserve) (A : Badges) (i : I)
    (st : (r.s i).Strict p (fun z => (y z).order) A)
    (X : r.poses A i) (j : A.slots → l.J) :
    r.cut D P A i (X.remark j) = r.cut D P A i X :=
  r.cut_inFilm h P A i st ⟨fun i => ⟨fun s => ⟨(1,_,1),rfl,(X.pair i).site_remark _ s⟩⟩,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications

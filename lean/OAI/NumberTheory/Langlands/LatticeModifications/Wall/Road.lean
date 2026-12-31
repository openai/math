module

public import OAI.NumberTheory.Langlands.AG.EO.Profile.Rect
public import OAI.NumberTheory.Langlands.LatticeModifications.SlotLevel.Star
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Pose
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReelTap

/-!
# Roads from the palette of an eon

* `road` to traffic upstairs (the slot path level)
* `streetOne` to traffic at level one.

The latter factors through any lower suitable raw level.
Together with `tap`, they express a pose.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid

open Langlands

open Langlands.AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {q : Eon} {r : ℕ}
    (h : q.Valid S r) (c : S.Center)

abbrev road : (h.reed c.i Unit).Y ⟶ S.uTrim q.m :=
  (h.reed c.i Unit).base ≫ S.run h.fits

abbrev roadMap :
    (h.reed c.i Unit).act.gd.Map (S.traffic q.m) (h.road c) :=
  (h.reed c.i Unit).e.map.trans (S.runMap h.fits)

lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.one_m (q : Eon) : 1 ≤ (q.m : ℕ∞) := by
  exact_mod_cast NeZero.pos q.m

abbrev streetOne := h.road c ≫ S.descendTrim q.one_m

abbrev streetMap := (h.roadMap c).trans (S.descendTrimMap q.one_m)

variable {l : ℕ} (k : l ≤ q.l) (a : S.Fits 1 l)

lemma street_via :
    h.streetOne c = (h.reed c.i Unit).focus k ≫ S.run a :=
  congrArg (_ ≫ ·) (S.cross_run a h.fits q.one_m (by exact_mod_cast k))

lemma street_arr :
    (h.streetMap c).arr = ((h.reed c.i Unit).focus_equivariant k).map.arr ≫
      (S.runMap a).arr := by
  have kk : (l : ℕ∞) ≤ (q.l : ℕ∞) := by exact_mod_cast k
  refine (congrArg ((h.reed c.i Unit).e.map.arr ≫ ·)
    (S.cross_run_arr a h.fits q.one_m kk)).trans ?_
  rw [← Category.assoc]
  congr 1
  exact hom_ext fun _ _ => Reframe.Arrow.ext rfl (Shape.Actor.lower_lower ..)

variable [ChowBM R.k] [Biv (Space R.k)] [TrayAPI R.p R.k R.n R.E]

def roadPose : c.Pose (h.height c.i) (h.reed c.i Unit).Y where
  traffic := h.streetOne c
  wing := h.pipe c.i Unit
  align := by
    rw [(h.pb_pipe ..).w]
    rfl

variable {X : Space R.k}

omit [ChowBM R.k] [Biv (Space R.k)] [TrayAPI R.p R.k R.n R.E] in
lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Pose.focal
    {c : S.Center} {L} (P : c.Pose L X) (x : X.Pt)
    (aim : ptMap P.traffic x ∈ c.aim) :
    ptMap P.wing x ∈ L.focal R.p R.k R.σ c.a := by
  rw [SlotLevel.focal, Set.mem_preimage, (c.a.eye_pb ..).flip.range_ptMap, Set.mem_preimage,
    ← ptMap_comp (palette.proj ..), ← ptMap_comp,
    ← Category.assoc, P.align, ptMap_comp]
  exact aim

lemma rect_pose (t : EO.Profile (h.reed c.i Unit).act.gd X)
    {b : X ⟶ S.uTrim q.m} (rb : (t.post (h.roadMap c)).Rect b) :
    ∃ P : c.Pose (h.height c.i) X,
      (t.post (h.streetMap c)).Rect P.traffic ∧
      (t.post (h.tap c.i Unit)).Rect P.wing := by
  have goal : ((t.post (h.tap c.i Unit)).post
      ((h.height c.i).tray R.p R.k R.σ Unit).map).Rect (b ≫ S.slot _ c.i) :=
    EO.Profile.Rect.post_same
      (F := (h.roadMap c).trans (S.slotMap _ c.i)) (P := t)
      (J := (h.tap c.i Unit).trans ((h.height c.i).tray R.p R.k R.σ Unit).map)
      (h.pb_pipe ..).w.symm (h.tap_arr ..).symm (rb.post (S.slotMap _ c.i))
  have := ((h.height c.i).tray_acyclic R.p R.k R.σ).obj
  obtain ⟨w,rw,e⟩ := goal.lift ((h.height c.i).tray R.p R.k R.σ Unit).cart
  exact ⟨⟨b ≫ S.descendTrim q.one_m,w,by rw [e]; rfl⟩,
    rb.post (S.descendTrimMap _), rw⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid

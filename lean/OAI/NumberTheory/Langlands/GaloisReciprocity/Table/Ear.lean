module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Tune.Expensive

/-!
# Half detectors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

lemma Strong.pushLeg {t : Terrain} {d e : Desk t} {x} (h : Strong d x) (f : d.Push e) :
    Strong e (f.f x) := by
  obtain ⟨_,rfl⟩ := h
  exact ⟨_,(f.f_sf _).symm⟩

namespace Tune

variable {t : Terrain} {R : Type} [CommRing R] [Finite R] {Q : Quest t R}
  (a : Tune Q)

open Classical

def blockCut (i) (v) :=
  box (a.rig i).blk.leg (fun _ => (a.c.x i).trial (a.c.q i) a.e a.c.u (a.row v))

lemma blockStrong (i v) : Strong (a.rig i).blk.e.toDesk (a.blockCut i v) :=
  Strong.iInf fun _ => ((a.c.sharp i).trial ..).pushLeg _

abbrev BlockSeq := (i : ℕ) → (a.rig i).blk.e.F.Single

def own (v : Q.Row) : Q.Row → a.BlockSeq := fun _ i => a.blockCut i v
def rival (v : Q.Row) (w : Q.Row) : a.BlockSeq := if w = v then ⊥ else a.own w w

variable (b : Bool)

def listen (w) (x : a.BlockSeq) :=
  a.see fun i => (a.arm i b).f (((a.rig i).half.leg w).f (x i))

def pos (v) := knot (fun w => a.listen b w (a.own v w))

def neg (v) := pile (fun w => a.listen b w (a.rival v w))

lemma listen_own (w v) :
    a.listen b w (a.own v w) = knot (fun j => a.note (some (b,w,j)) v) := by
  refine Eq.trans ?_ (a.zoom.see_meet (fun i j => a.trial i (some (b,w,j)) v))
  refine congrArg a.see (funext fun i => ?_)
  rw [own,blockCut,box_push,box_push]
  unfold box
  exact iInf_congr fun j => (a.trial_leaf i (b,w,j) v).symm

lemma listen_rival (w v) (h : w ≠ v) :
    a.listen b w (a.rival v w) = knot (fun j => a.note (some (b,w,j)) w) := by
  rw [rival,ite_eq_right h,listen_own]

lemma listen_null (v) : a.listen b v (a.rival v v) = ⊥ := by
  rw [rival,ite_eq_left rfl]
  change a.see _ = a.see (fun _ => ⊥)
  refine congrArg a.see (funext fun i => ?_)
  rw [Pi.bot_apply,((a.rig i).half.leg v).f.app_bot,(a.arm i b).f.app_bot]

lemma bed_pos (v) : a.bed v ≤ a.pos b v := by
  refine le_knot.mpr fun w => ?_
  rw [listen_own]
  exact le_knot.mpr fun _ => a.bed_note ..

lemma bed_neg {v w} (h : w ≠ v) : a.bed w ≤ a.neg b v := by
  unfold neg
  refine le_trans ?_ (le_pile _ w)
  rw [listen_rival _ _ _ _ h]
  exact le_knot.mpr fun _ => a.bed_note ..

def receive (x : (i : ℕ) → (a.rig i).half.e.F.Single) :=
  a.see fun i => (a.arm i b).f (x i)

lemma box_listen (x : Q.Row → a.BlockSeq) :
    a.receive b (fun i => box (a.rig i).half.leg (fun w => x w i)) =
      knot (fun w => a.listen b w (x w)) := by
  simp only [receive, box_push]
  unfold box see
  rw [Zoom.see_meet]
  rfl

lemma bars_listen (x : Q.Row → a.BlockSeq) :
    a.receive b (fun i => bars (a.rig i).half.leg (fun w => x w i)) =
      pile (fun w => a.listen b w (x w)) := by
  simp only [receive, bars_push]
  unfold bars see
  rw [Zoom.see_join]
  rfl

lemma listen_inf (w) (x y) :
    a.listen b w (x ⊓ y) = a.listen b w x ⊓ a.listen b w y := by
  change a.see _ = a.see _
  refine congrArg a.see (funext fun i => ?_)
  rw [Pi.inf_apply,((a.rig i).half.leg w).f.app_inf,(a.arm i b).f.app_inf]
  rfl

lemma strip (v) :
    a.pos b v ⊓ a.neg b v ≤ pile (fun w =>
      a.listen b w (a.own v w) ⊓ a.listen b w (a.rival v w)) := by
  simp only [← listen_inf]
  rw [pos,neg,← box_listen,← bars_listen,← bars_listen]
  refine a.zoom.monotone fun i => ?_
  simp only [Pi.inf_apply]
  rw [← (a.arm i b).f.app_inf]
  exact (a.arm i b).f.mono ((a.rig i).half.stack.strip ..)

def plug (x : (i : ℕ) → (a.rig i).half.e.S.Single) : a.scene.S :=
  a.zoom.see fun i => (a.arm i b).s (x i)

lemma plug_receive {x : (i : ℕ) → (a.rig i).half.e.F.Single}
    (h : ∀ i, Strong (a.rig i).half.e.toDesk (x i)) :
    ∃ y, a.scene.sf (a.plug b y) = a.receive b x := by
  choose y e using h
  refine ⟨y, ?_⟩
  change a.see (fun i => (a.d i).sf ((a.arm i b).s (y i))) = a.see _
  refine congrArg a.see (funext fun i => ?_)
  rw [← (a.arm i b).f_sf,e]

lemma plug_pos (v) : ∃ y, a.scene.sf (a.plug b y) = a.pos b v := by
  rw [pos,← box_listen]
  exact a.plug_receive b fun _ => Strong.iInf fun _ => (a.blockStrong _ _).pushLeg _

lemma plug_neg (v) : ∃ y, a.scene.sf (a.plug b y) = a.neg b v := by
  rw [neg,← bars_listen]
  refine a.plug_receive b fun i => Strong.iSup fun w => Strong.pushLeg ?_ _
  simp only [rival]
  split
  · exact ⟨_,(a.rig i).blk.e.sf.app_bot⟩
  · exact a.blockStrong ..

end Tune

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table

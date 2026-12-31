module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Detect
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Wool
public import OAI.NumberTheory.Langlands.LatticeModifications.Tuned

import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic

/-!
# Marking windows preserve cuts

For any site sample we may change each pair via a window with
trivial archimedean component. Detection law gives full observability
at the identity, hence identical cuts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {q : l.Quake} {y : ℕ → S.QuakeShape}
  {v : Venue l y} {Z : Finset ℕ}

def Venue.Pose.reframe (P : v.Pose Z) (w : l.Window) : v.Pose Z where
  pair i := (P.pair i).window w
  offset := P.offset

variable (hk : l.Kinematics) (hd : l.Detection) {w : l.Window} (hw : w.1 = 1)
include hk hd hw

lemma window_offset_fully {s} (x : q.Site s) (g d b j) :
    ((x.offset g).path d b j).Fully (((x.window w).offset g).path d b j) 1 := by
  have h := hd.window x w d b j
  rw [hw,map_one,inv_one] at h
  simpa only [one_mul,mul_inv_cancel] using
    (((hk.offset x g d b j).symm.trans h).trans (hk.offset _ g d b j))

variable [ShellAPI] {K : LabelKit} {R : RateAtlas K}

lemma Choir.window_offset_vibe {s} {G} {Q : Choir R G p} (hQ : Q.Valid) (x : q.Site s) (g)
    {t} (ht : Ordered p q.shape s t) (m j tuner) :
    Q.vibe tuner ((x.offset g).songs t m j) = Q.vibe tuner (((x.window w).offset g).songs t m j) := by
  unfold Choir.vibe
  congr 1
  ext1 r
  rw [hQ.sing_eq (T' := ((x.window w).offset g).songs t m j r)]
  · exact S.chassis.msg_valid ..
  · exact hk.song_sane _ (subset_closure ht) ..
  · exact hk.song_sane _ (subset_closure ht) ..
  · exact window_offset_fully hk hd hw x g _ _ _

variable [GenericKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} (hD : D.choir.Valid)
include hD

lemma Vox.signalCut_reframe (x m r s) (P : v.Pose Z) (i : Sigil)
    (hi : Ordered p (y i.1.slot) (s.side i.1.col) (s.color i.1.col)) :
    D.signalCut x m r s (P.reframe w) i = D.signalCut x m r s P i := by
  unfold Vox.signalCut
  split
  next h =>
    have eq j : D.vibe ((P.reframe w).songs s i.1 h (m i) j) = D.vibe (P.songs s i.1 h (m i) j) :=
      (Choir.window_offset_vibe hk hd hw hD ((P.pair ⟨_,h⟩).site _) _ hi ..).symm
    unfold Vox.chip
    refine D.weave.tuck_congr _ _ _ fun j _ => ?_
    unfold Vox.leaf Vox.signal
    rw [eq]
  next => rfl

lemma Station.cut_reframe {I : Type*}
    (r : Station I l y) (b : Reserve) (A : Badges) (i) (P : r.poses A i)
    (h : (r.s i).Strict p (fun z => (y z).order) A) :
    r.cut D b A i (P.reframe w) = r.cut D b A i P := by
  refine D.weave.tuck_congr _ _ _ fun j hj => Vox.signalCut_reframe hk hd hw hD _ _ _ _ _ _ ?_
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
  exact h k hk

end OAI.NumberTheory.Langlands.LatticeModifications

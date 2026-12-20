/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Unary

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA hiding Solo
open Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

open RP

open Crystal.Deck

/-- Vertical activation+probe suffix. -/
def probeAfter (S : V.Pt) (h : Hist) (d : Duet) (c : Clocks) :=
  D.pulse (duetRow d 1) (isnd c) (wick h.retire) (D.twin S h d c)

@[legal] theorem legal_probeAfter : Legal (@probeAfter A _ E V) := by
  unfold probeAfter; legal

namespace Anchor

variable {D} {S : V.Pt} {a : Bay} (p : D.Anchor S a)
variable {h : Hist} {d : Duet}
include p

theorem child_ok (w : a.Within h) (c) : (h.snoc c).OK := by
  simpa using (p.snoc w c).ok (Bay.here _)

theorem tap (w : a.Within h) (r) {t} (b : |t| ≤ horizon) :
    D.start S (h.snoc (.tap r t)) = D.solo S h r t := by
  rw [D.start_snoc S (p.child_ok w _),D.advance_tap _ _ _ b]; rfl

theorem tap_moves (w : a.Within h) {c r} (z : (h.snoc c).Fresh r) {t} (b : |t| ≤ horizon) :
    Close fine (D.solo S (h.snoc c) r t) (D.stepMap h c (D.solo S h r t)) := by
  have e := (p.echo w z).close (Solo.last t).duo
  simp only [stepMap,D.duoseg_duo,D.single_last _ _ b,
    ← D.start_snoc S (p.child_ok w c)] at e
  exact e

variable (w : a.Has h d)
include w


theorem after_v {c} (x : Center c) :
    Close report (D.twin S h d c)
      (D.solo S (h.snoc (.tap (duetRow d 1) (isnd c))) (duetRow d 0) (ifst c)) := by
  rw [solo,activate,p.tap w.1 _ x.2]
  exact (p.plate w).stage_pair x.1 x.2

theorem after_h {c} (x : Center c) :
    Close report (D.twin S h d c)
      (D.solo S (h.snoc (.tap (duetRow d 0) (ifst c))) (duetRow d 1) (isnd c)) := by
  rw [solo,activate,p.tap w.1 _ x.1,twin,activate,both,stage_swap]
  exact (p.plate w).symm.stage_pair x.2 x.1

theorem after_pulse {c} (x : Center c) :
    Close report (D.probeAfter S h d c)
      (D.solo S (h.snoc (.pulse (duetRow d 1) (isnd c))) (duetRow d 0) (ifst c)) := by
  have f : (h.snoc (.pulse (duetRow d 1) (isnd c))).Fresh (duetRow d 0) := by
    simp [duet_ne,w.hor.2.2]
  have e := (p.tap_moves w.1 f x.1).symm
  rw [stepMap,D.advance_pulse _ _ _ x.2] at e
  have u := p.after_h w x
  rw [solo,activate,p.tap w.1 _ x.1] at u
  refine Close.trans (Y := D.pulse (duetRow d 1) (isnd c) (wick h.retire)
    (D.stage (.one (duetRow d 1) (isnd c)) (D.solo S h (duetRow d 0) (ifst c))))
    ?_ (by trop)
  unfold probeAfter
  trop [D.pulse_d (wick h.retire) (duetRow d 1) (D.twin S h d c)
    (D.stage (.one (duetRow d 1) (isnd c)) (D.solo S h (duetRow d 0) (ifst c))) (isnd c)]

end Anchor
end OAI.NumberTheory.RankCircuits.Harp.Instrument

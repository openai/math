/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Phrase
public import OAI.NumberTheory.RankCircuits.Collision.ClipSeen
public import OAI.NumberTheory.RankCircuits.Collision.SlopeX

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window

variable [PlaceAPI]
variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)

namespace Compass

variable {s : Slot} (h : Sector ξ ε s)

lemma y_seen : (R.car h).Seen 0 (R.y s) := by
  rw [R.y_eq]
  exact R.table.cold.center h

lemma run_seen {w x} (p : HasSt (w/(ε*hsqrt s.a)) x) :
    (R.car h).Seen (fun z => x*z.1) ((R.stage s).run (iconst _ w)) := by
  rw [stage,F.run_scalar R.eps]
  exact R.table.cold.motion h _ _ p

variable (P : Phrase) {x : ℝ}

lemma spin_seen (p : Pitch s.a x) (i : lane) :
    (R.car h).Seen (fun z => P.tone i x z.1) (R.spin P s (iconst _ i)) := by
  have a := R.run_seen h (whirr_rate _ _ i p R.eps.1 P.colors)
  have b := R.run_seen h (wow_rate P.d P.q i p R.eps.1)
  have e := seenClip (R.y_seen h) a P.q.clip.le (whirrWidth P.d P.q i)
  have f := seenClip (R.y_seen h) b (div_pos P.q.clip P.d.jitter).le (wowWidth P.d P.q i)
    (by trop [lip_finite P.d P.q i])
  have g := e.seg f (t:=1/2) (by constructor <;> norm_num)
  rw [show std (1/2 : ℝ) = 1/2 by standardize; norm_num] at g
  rw [spin,(R.audible h).spin_scalar]
  convert g using 1
  · funext z; exact note_eq ..
  · rfl

lemma vote_eq (s r) :
    R.vote P s r = adjoin (R.spin P s r) P.amp (z.main.rampX s) := rfl

end Compass
end OAI.NumberTheory.RankCircuits.Collision

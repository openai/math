/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Rocket.Bare
public import OAI.NumberTheory.RankCircuits.Rocket.Receiver
public import OAI.NumberTheory.RankCircuits.Harp.Sound
public import OAI.NumberTheory.RankCircuits.Glaze.Chain

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX Arena
set_option synthInstance.maxSize 4096
open Harp
variable (z : Archive) [z.Ukulele]


def hiHarp : Instrument z.E z.High :=
  Instrument.receive le_rfl (fun i => z.atop (noteMat i))

lemma hi_note_apply (i X) :
    z.hiHarp.note i X = (z.atop (noteMat i) X).owe X (-gS.res (offset i)) :=
  Instrument.receive_note ..

omit [z.Ukulele] in
lemma inBudget_note (i : Note z.E) : z.InBudget (noteMat i) := by trop [price_note i]


variable {z} {x : z.Z.Pt}
lemma forward_note (p : x.Fits gS) (i) :
    Tracks (z.harp.note i x) (z.hiHarp.note i (z.forward x)) := by
  rw [z.harp_note_apply,z.sound_note,z.hi_note_apply,
    ← forward_driveAux (z.inBudget_note i) (full_note i) p]
  apply z.forward.owe _ p
  · rw [← Scale.res_neg, ← Scale.res_neg]; rtrop [offset_size i, (by trop : gS ≤ topS)]
  exact ((z.driveAux _).embeds.fits_iff _).mpr p

lemma forward_loss (p : x.Fits gS) (μ : Mix gS (Note z.E)) :
    Tracks (z.harp.loss (μ.lift (by trop)) x)
      (z.hiHarp.loss μ (z.forward x)) :=
  Instrument.tracks_loss _ μ fun i _ => forward_note p i

lemma forward_band (p : x.Fits gS) {b} (a : Sparse b) (s) :
    Tracks (z.harp.band (topAudible b) s x)
      (z.hiHarp.band a.audible s (z.forward x)) :=
  forward_loss p (s.sparse a)

end OAI.NumberTheory.RankCircuits.Archive

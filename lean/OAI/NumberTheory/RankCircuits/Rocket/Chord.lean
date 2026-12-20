/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Rocket.Radar
public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Studio
public import OAI.NumberTheory.RankCircuits.Flags.Envelope

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX Arena Harp Dynamo
set_option synthInstance.maxSize 4096
variable (z : Archive)


variable {z} {L K : Loss z.Z} {M N : Loss z.High}

namespace Relays
lemma optimum (g : z.Relays L M) (w : Weights)
    (X : Pin → z.Z.Pt) (t : ∀ i, (X i).Fits gS) :
    Tracks (L.optimum w X) (M.optimum w (fun i => z.forward (X i))) := by
  unfold Loss.optimum
  rw [← g.prox w X t]
  exact g.objective w t (L.fits_prox z.forward.le w t)

lemma moreau (g : z.Relays L M) {x : z.Z.Pt} (p : x.Fits gS) :
    Tracks (L.envelope.D x) (M.envelope.D (z.forward x)) := by
  simpa [Loss.optimum,Loss.prox_diag,← Loss.envelope_eq]
    using g.optimum .unary (fun _ => x) (fun _ => p)

lemma add (g : z.Relays L M) (f : z.Relays K N) :
    z.Relays (L + K) (M + N) :=
  ⟨fun p => Tracks.plus z.forward.le (g.value p) (f.value p),
   fun y => add_le_add (g.project y) (f.project y)⟩

lemma smul (g : z.Relays L M) {c : topS.R} {d : gS.R} (t : Tracks c d) :
    z.Relays (c • L) (d • M) where
  value p := Tracks.prod z.forward.le (by rtrop [z.forward.le]) (g.value p)
  project y := mul_le_mul_of_nonneg_left (g.project y) (le_max_right ..)

end Relays

variable (z)

lemma relays_atop [z.Ukulele] {A} (m : z.InBudget A) (h : NF.Full A)
    {c : topS.R} {d : gS.R} (t : Tracks c d) :
    z.Relays (Loss.owe (z.driveAux A) c) (Loss.owe (z.atop A) d) where
  value p := by
    rw [Loss.owe_apply,Loss.owe_apply,← forward_driveAux m h p]
    exact z.forward.owe (((z.driveAux _).embeds.fits_iff _).mpr p) p
      (by rtrop [z.forward.le])
  project y := by
    rw [Loss.owe_apply,Loss.owe_apply,← z.radar_atop m h]
    exact z.radar_owe ..

end OAI.NumberTheory.RankCircuits.Archive

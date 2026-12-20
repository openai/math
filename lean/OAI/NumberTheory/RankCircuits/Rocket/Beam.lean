module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import OAI.NumberTheory.RankCircuits.Rocket.Radiator
public import OAI.NumberTheory.RankCircuits.Rocket.Chord
public import OAI.NumberTheory.RankCircuits.Rocket.Report

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX Arena Harp Dynamo Hearth Tunnel
set_option synthInstance.maxSize 4096
variable (z : Archive) [z.Ukulele]
variable [z.Printer]

variable {z} {p : Permit} {Y : z.Z.Pt} {d : Tag} {w : Weights} {X : Pin → z.Z.Pt}

lemma Node.fits (h : z.Node p Y) : Y.Fits gS := h.visored.fits (by rtrop)

namespace Charged
variable (h : z.Charged p d w X Y)
include h

lemma in_fits (i) : (X i).Fits gS := Node.fits (h.input i)
lemma out_fits : Y.Fits gS := Node.fits h.output

lemma charge_mod : gS.Mod (z.harp.cost d Y).val := by
  have f := h.gap 0
  rw [Loss.zero] at f
  rtrop [(z.forward.track_fid w h.in_fits Pt.fits_zero).mod,
    (z.forward.track_fid w h.in_fits h.out_fits).mod,
    (z.harp.cost d).nonneg Y]

lemma charge_tracks :
    Tracks (z.harp.cost d Y) (gS.res (z.harp.cost d Y).val) :=
  tracks h.charge_mod

lemma beam (R : z.Radiator) :
    z.hiHarp.Report (d.score z.E) w (fun i => z.forward (X i)) (z.forward Y)
      (gS.res (z.harp.cost d Y).val) := by
  intro ε he
  obtain ⟨b,s,p,q⟩ := R h ε he
  have r := z.relays_band s (d.score z.E)
  have t : Tracks (topS.res ε.val) ε := by rtrop [z.forward.le]
  refine ⟨b,s, Tracks.mono_cmp z.forward.le
    (r.value h.out_fits) (h.charge_tracks.plus z.forward.le t) p, ?_⟩
  intro Z
  apply le_trans _ (add_le_add ((z.hiHarp.band _ _).optimum_le _ _ _) le_rfl)
  apply Tracks.mono_cmp z.forward.le
    (h.charge_tracks.plus z.forward.le (z.forward.track_fid w h.in_fits h.out_fits))
    ((r.optimum w X h.in_fits).plus z.forward.le t)
  rw [h.eq]
  exact q

end Charged
end OAI.NumberTheory.RankCircuits.Archive

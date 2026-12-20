/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.CacheTuned
public import OAI.NumberTheory.RankCircuits.Harp.Airy

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Arena Harp Harp.Pattern Harp.Cache ScaleSeq
set_option synthInstance.maxSize 4096
variable {z : Archive} [z.Ukulele]
  {I : NSA.Obj.{0}} {X : z.Z.Pt}

open Tally

variable {P : Pool z.E I}

private lemma paid_pool (r : z.Bass P X) (i) :
    z.PaidTap X (P.root i) (P.rate i) := by
  have := r.ready.small.finite
  refine ⟨r.ready.fine _, fun b => ?_⟩
  have h := (r.plays (r.ready.peg (ipair i (std b)))).mod
  simpa [plunk,tap] using h

variable (z)

theorem cache_leash : z.SlantLeash := by
  intro I P X v r vm
  have sm := r.ready.small
  have := sm.finite
  obtain ⟨L,size,small⟩ := vm.counts
  suffices z.leash (P.rod v) X =ₐ[gS.v] (0 : topS.R) by rtrop
  rw [leash_apply]
  vfocus_sum
  intro j
  have bnd := checkPower_bound j
  have m : gS.Mod (checkPower j / tiltBudget) := by trop
  obtain ⟨D,w,lm,-⟩ := capacity m m
  have pages := draw_mist P v L _ (peaks_le z.E P.rate) small (checkPower j)
    (fun i => by
      rw [peaks_at]
      have lit := literal_peak z.E (r.ready.fine i).floor 0
      trop only [lit, r.tiny i, r.ready.fine i, sm.mod, size i, bnd])
    lm
  have tuned := cache_tuned w P.rate P.root (paid_pool r) (fun _ i => by
    have e := r.pass i
    unfold TiltPass at e
    rtrop)
  have zero : ((0:ℕˢ) : ℝˢ) = 0 := by standardize; simp
  have pay := tuned.fare r.gentle r.fits Vivid.one Vivid.one
    ((Vivid.tilt _).pow (mod_checkPower j)).soft (by trop) (by trop)
    pages (by trop) m (t:=clickAt j) (by unfold clickAt; rtrop)
  rw [note_tilt_noise]
  rtrop

end OAI.NumberTheory.RankCircuits.Archive

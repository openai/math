module

public import OAI.NumberTheory.RankCircuits.Freeze.Museum
public import OAI.NumberTheory.RankCircuits.Freeze.Wavelength

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck Tunnel Harp Dynamo Hearth VF St

set_option synthInstance.maxSize 4096

variable {g : Scale} {z : Archive} {s : Slot}

variable [PlaceAPI]
variable [Rails]
variable [z.Ukulele] [z.Printer] [z.Airtime]
variable [z.Weld] [z.RichHarp]

set_option linter.unusedSectionVars false
variable [SQ.Passage]

namespace Cruise.Arrived
variable {R : Cruise z} {Y : Family z} (h : R.Arrived Y)

variable (l : Low s)
include l

private theorem floor (j : ℤˢ) :
    shearAmount s.a (phase s.a j) = j := by
  unfold shearAmount phase
  have p : 0 < shearBase := by trop only
  have q : 0 < hsqrt s.a := by trop only [l.good]
  field_simp
  standardize; simp

include h

theorem wave {p q : Pano z} (a : NS p) (b : NS q)
    (j : ℤˢ) (n : NS (phase s.a j)) :
    ((atSlot s (R.burner.returner j) ((Y p).Ypt s)).d ((Y q).Ypt s)).val ≤ₐ[2]
      hdist (p.chamber (phase s.a j)) (q.chamber 0) := by
  let i := inbound s (R.burner.returner j)
  have u := small_shear l n
  obtain ⟨_,v,_⟩ := h.played
  have d := h.geo.tilt l v a b n
  rw [floor l] at u d
  change ((i _).d _).val ≤ₐ[2] _ at d
  have k := R.burner.returner_couple l u
  rw [((k _ _ _).mpr ((h.dawn a).local_ticket l)).d ((h.dawn b).local_ticket l)]
  change ((i _).d _).val ≤ₐ[2] _
  have t := (i ((Y p).Poolpt s)).abs_d_sub_pair (i (R.land l p)) ((Y q).Poolpt s) (R.land l q)
  rw [i.d] at t
  rtrop only [d,t,h.tiny l a,h.tiny l b]

theorem remote :
    Remote R.burner (fun p => display s (Y (inset p))) := by
  intro p q a b j m
  have n := ns_real.mpr m
  have d := h.wave l (inset_ns a) (inset_ns b) j n
  rw [inset_view] at d
  have pa := h.dawn (inset_ns a)
  have pb := h.dawn (inset_ns b)
  let u := R.burner.rock (iconst _ j)
  have f : (R.burner.dock s le_rfl u (display s (Y (inset p)))).Fits gS := by
    obtain ⟨_,k,v⟩ := display_fits pa s
    exact ⟨_,k,(Arena.Obj.Iso.box ..).mpr v⟩
  have e := (skimStage z s).d f (display_fits pb s)
  rw [skim_display pb] at e
  rw [show skimStage z s (R.burner.dock s le_rfl u (display s (Y (inset p)))) =
      atSlot s (R.burner.returner j) (skimStage z s (display s (Y (inset p)))) from
      R.burner.skim_dock _ (display_fits pa s) _, skim_display pa] at e
  unfold u at e
  rtrop only [d,e,(a.pan_chamber n).hdist (b.pan_chamber (t:=0) (ns_std _))]

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Cruise.Arrived

module

public import OAI.NumberTheory.RankCircuits.Freeze.Splendor
public import OAI.NumberTheory.RankCircuits.Freeze.Outcrop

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

private theorem fee_le (p : Dome z.E) (i : Dot z.E) :
    (inset p).price (std (pixelVector z.E (Pi.single i 1))) ≤ p.swap.charge := by
  rw [pixelVector,inset_price,
    show (fun k => (((Pi.single i 1 : Dot z.E → ℤ) k : ℤ):ℝ)) = Pi.single i 1 by
      ext; simp [Pi.single_apply]]
  standardize
  rw [Panel.charge_sum,Panel.swap_swap]
  exact Finset.single_le_sum (f:=fun j => p.price (Pi.single j 1))
    (fun _ _ => Panel.price_nonneg ..) (Finset.mem_univ i)

section

variable (hs : s.Good gS)
include h hs

private theorem toll (l : z.main.Live s) {p : Pano z} (a : NS p)
    {d : ℕˢ} (m : R.burner.heat d ≼ 1) (x : Dot z.E → ℤ) (n : x ≠ 0) {T} (j : Blue T) :
    ((R.burner.reef l).splash (display s (Y p)) (test d (idir x) T)).val ≤ₐ[Q 2040]
      12 * p.price (std (pixelVector z.E x)) * R.burner.heat d := by
  rw [Reef.splash_eq,Torch.reef_act]
  have f := display_fits (h.dawn a) s
  let u := plain z (test d (idir x) T)
  have g : (R.burner.dock s le_rfl u (display s (Y p))).Fits gS := by
    obtain ⟨c,k,z⟩ := f
    exact ⟨c,k,(Arena.Obj.Iso.box ..).mpr z⟩
  have lo : gS ≤ Camp.main.G := by trop only
  have e := (skim z s lo).owe_zero g f
  unfold u at e
  rw [R.burner.skim_dock lo f,Torch.inject (R.emit ..),
    show skim z s lo (display s (Y p)) = _ from skim_display (h.dawn a) s] at e
  have k := h.scaled hs j (h.toPresto.tuned x) (pixelVector_nonzero n) a m
  rw [dripLoss,Loss.owe_apply,min_self] at k
  rtrop only [e,k]

theorem paid (l : z.main.Live s) {p : Dome z.E} (a : NS p)
    (d) (_ : d ∣ masterN z.E) (m : R.burner.heat d ≼ 1) :
    (R.burner.reef l).Paid (display s (Y (inset p))) d
      (Camp.main.G.res (chill + (20 * p.swap.charge) * R.burner.heat d)) := by
  have c := charge_rate a.pan_swap
  have u : 0 ≤ p.swap.charge := by standardize; exact Panel.charge_nonneg _
  have v : 0 ≤ R.burner.heat d := by trop only [R.burner.heat_unfold d,R.burner.heat_eq]
  refine ⟨shelf (h.dawn (inset_ns a)) hs (by trop only) le_rfl _
    ((wharf z s).projects_project _ _) (by rtrop only [c,u,v,m]),?_⟩
  intro i w
  obtain ⟨i,rfl⟩ := std_covers i
  rw [pin,← idir_spike]
  have e := h.toll hs l (inset_ns a) m (Pi.single i 1) (by simp) (basic_blue _ w)
  have k := e.trans (.of_le (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (fee_le p i) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (show (12:ℝˢ) ≤ 20 by norm_num) u)) v))
  rtrop only [c,u,v,m,k]

theorem beacon : Beacon R.burner (fun p => display s (Y (inset p))) := by
  refine ⟨mirror_inset (Y:=fun p => display s (Y p)) (h.museum hs),?_,h.anti hs,?_,?_⟩
  · intro _ _ a b; exact h.ui hs (inset_ns a) (inset_ns b)
  · intro _ n _ j; exact calibrated_inset (Y:=fun p => display s (Y p)) (h.splendor hs n j)
  · intro l _ a; exact h.paid hs l a

end

def ignite : Flare z where
  torch := R.burner
  Y p := Y (inset p)
  legal_Y := by have k : Legal Y := h.legal; legal
  dawn a := h.dawn (inset_ns a)
  charge := h.charge
  rough := h.rough
  shines := h.beacon
  glimmers := h.remote

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Cruise.Arrived

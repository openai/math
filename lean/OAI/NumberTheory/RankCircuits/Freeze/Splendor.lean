module

public import OAI.NumberTheory.RankCircuits.Freeze.Score
public import OAI.NumberTheory.RankCircuits.Freeze.Diamond
public import OAI.NumberTheory.RankCircuits.Freeze.Shelf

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

variable (hs : s.Good gS)
include h hs

theorem stage_mirror : HMirror (fun p => (Y p).Ypt s) := by
  intro p q a b; rtrop only [h.d_stage hs a b,a.hdist b]

theorem shines {x : Port z.E → ℝ} (n : x ≠ 0) (ortho : x (stern z.E) = 0)
    {v} (r : R.Rings v x) {T} (j : Blue T) :
    Calibrated (fun p => (Y (std p)).Ypt s) x (R.billLoss s v T) := by
  obtain ⟨w,k⟩ := h.toPresto.instrument (Pi.single (stern z.E) 1)
  obtain ⟨b,a,d,t,e⟩ := tuning r k
  have l : z.main.Live s := by trop only [hs]
  have u : gS ≤ Camp.main.G := by trop
  rw [← t.fee,Torch.tideAt_eq _ l]
  have price {a' y v'} (r : R.Couplet b a' y v') :
      ((R.tuner b).reefAt l u).Priced ((R.tuner b).toll gS)
        (fun p => (Y (std p)).Ypt s) y a' := by
    intro T j p
    rw [← Torch.tideAt_eq,r.fee]
    have i := h.price hs j r.1 (ns_std p)
    rwa [HPanel.price_std,Scale.res_std] at i
  apply Reef.Diamond.calibrated (e:=Pi.single (stern z.E) 1) (b:=d) _ j
  refine ⟨by rtrop only,n,by simp,by simp [ortho],(h.stage_mirror hs).mirror,
    ?_,price t,?_,?_,?_⟩
  · intro p
    have dn := h.dawn (ns_std p)
    exact ⟨_,shelf dn hs le_rfl u _ (dn.Ypt s) le_rfl,by rtrop only⟩
  · intro q _
    exact price (e.nat q).choose_spec
  · intro p q _ _
    exact price ((e.nat q).choose_spec.sub (t.nat p).choose_spec).choose_spec
  · intro q nz
    obtain ⟨_,i⟩ := e.nat q
    have u : (q:ℝ) • (Pi.single (stern z.E) 1 : Port z.E → ℝ) = Pi.single (stern z.E) q := by
      funext; simp [Pi.single_apply]
    rw [u] at i
    refine ⟨_,j,?_⟩
    rw [← Torch.tideAt_eq,i.fee]
    exact h.burst hs j (by positivity) i.1

theorem splendor {x : Dot z.E → ℤ} (n : x ≠ 0) {T} (j : Blue T) :
    HCalibrated (fun p => display s (Y p)) (std (pixelVector z.E x))
      (R.burner.tide s (test R.burner.c (idir x) T)) := by
  have u : gS ≤ Camp.main.G := by trop only
  have k := h.toPresto.tuned x
  have nz := pixelVector_nonzero n
  apply Calibrated.extend _ (h.museum hs) nz
  · intro p a
    have e := R.burner.skim_tide le_rfl u
      (display_fits (h.dawn a) s) (test R.burner.c (idir x) T)
    rw [R.bill_test,show skim z s u (display s (Y p)) = _ from skim_display (h.dawn a) s] at e
    rtrop only [e,h.price hs j k a,standard_price a nz]
  · apply R.burner.tide_calibrated le_rfl u
      (fun p => display_fits (h.dawn (ns_std p)) s)
    rw [R.bill_test,show (fun p => skim z s u (display s (Y (std p)))) =
      (fun p => (Y (std p)).Ypt s) from funext fun p => skim_display (h.dawn (ns_std p)) s]
    exact h.shines hs nz rfl k j

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Cruise.Arrived

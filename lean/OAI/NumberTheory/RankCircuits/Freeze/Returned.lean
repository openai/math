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

namespace Cruise
variable (R : Cruise z)

def dripLoss (s) (v) (T) :=
  Loss.owe (z.stageOp s (pickup R.vt v T)) 0

def billLoss (s) (v) (T) :=
  gS.res ((2*R.burner.eta)⁻¹) • R.dripLoss s (pound R.burner.c v) T

namespace Arrived
variable {R} {Y : Family z} (h : R.Arrived Y)
variable (hs : s.Good gS) {T : Pick z.E} (j : Blue T)
include h hs j

private theorem tick {p} (a : NS p) (v) :
    R.dripLoss s v T ((Y p).Ypt s) =
      R.fizz low0 v T ((Y p).Poolpt low0) := by
  have e := (h.dawn a).post hs low0_low
  rw [dripLoss,fizz,Loss.owe_apply,Loss.owe_apply]
  exact (z.post_act (pickup_varnish _ _ j) e).owe e _

private theorem fee {p} (a : NS p) (v) :
    R.dripLoss s v T ((Y p).Ypt s) =ₐ[gS.res (Q 2040)]
      R.fizz low0 v T (R.land low0_low (keepsake p)) := by
  rw [h.tick hs j a,fizz,Loss.owe_apply,Loss.owe_apply,min_self]
  have m := (z.post hs low0_low).mass
  rw [z.mass_stageView (by trop only [hs])] at m
  let i := z.poolAct low0 (pickup R.vt v T)
  have e := (i ((Y p).Poolpt _)).abs_owe_sub ((Y p).Poolpt _)
    (i (R.land low0_low (keepsake p))) (R.land low0_low (keepsake p)) 0
  rw [i.d₁] at e
  unfold i at e
  rtrop only [m,e,((Y p).Poolpt _).d₁_le_d (R.land low0_low (keepsake p)),h.near low0_low a]

omit h hs j in
private theorem price_adj {p : Pano z} (x : Port z.E → ℝ) (a : NS p) :
    HPanel.price (keepsake p) (std x) =ₐ[2] p.price (std x) := by
  obtain ⟨_,t⟩ := a
  exact ((keepsake_near t).pan_price (near_std x)).almost.trans
    (t.pan_price (near_std x)).almost.symm

theorem price {v x} (tr : R.Rings v x) {p : Pano z} (a : NS p) :
    R.billLoss s v T ((Y p).Ypt s) ≤ₐ[2] gS.res (p.price (std x)) := by
  refine AlmostLE.trans ?_ (AlmostLE.trans (h.toPresto.sing low0_low j tr (keepsake_ns a))
    (by rtrop only [price_adj x a,(a.pan_price (ns_std x)).bounded]))
  rw [billLoss,singing,Loss.smul_apply,Loss.smul_apply]
  have e := (h.fee hs j a (pound R.burner.c v)).mul_left
    (show max (gS.res ((2*R.burner.eta)⁻¹)) 0 ≼ₐ[gS.res (Q 2040)] 1 by rtrop only)
  rtrop only [e]

theorem scaled {v x} (tr : R.Rings v x) (hx : x ≠ 0) {p : Pano z} (a : NS p)
    {d : ℕˢ} (u0 : R.burner.heat d ≼ 1) :
    (R.dripLoss s (pound d v) T ((Y p).Ypt s)).val ≤ₐ[Q 2040]
      12 * p.price (std x) * R.burner.heat d := by
  have t : 0 ≤ R.burner.heat d := by trop only [R.burner.heat_unfold d,R.burner.heat_eq]
  have le := mul_le_mul_of_nonneg_right
    (show 10*HPanel.price (keepsake p) (std x) ≤ 12*p.price (std x) by
      trop only [price_adj x a,standard_price a hx]) t
  rtrop only [h.toPresto.fizz_bound low0_low j tr hx (keepsake_ns a) u0,le,
    h.fee hs j a (pound d v)]

omit h hs j in
private theorem pass {I J : Type*} {f : I → gS.R} {g : J → gS.R} {x : gS.R}
    (move : ∀ b, (∀ y, b ≤ f y) ↔ (∀ z, b ≤ g z))
    (q : ∀ z, x ≤ₐ[2] g z) (y) : x ≤ₐ[2] f y := by
  by_contra d
  have : (x+f y)/2 ≤ f y := (move _).mpr (fun z => by trop only [d,q z]) y
  trop only [d,this]

theorem burst {q : ℝ} (p : 0 < q) {v} (tr : R.Rings v (Pi.single (stern z.E) q)) :
    Mine.Burst ((Y 0).Ypt s) (q^2) (R.billLoss s v T) := by
  obtain ⟨_,f⟩ := h.placid
  have k := h.toPresto.pulse low0_low j f p tr
  have n : (R.land low0_low 0).d ((Y 0).Poolpt _) ≺ 1 := by
    rw [Pt.d_comm]; exact h.tiny low0_low (ns_std _)
  rw [Mine.Burst,Loss.envelope_eq]
  refine pass (f:=fun u =>
      (gS.ofReal (Real.exp 3 / q^2) • R.billLoss s v T) u + u.d ((Y 0).Ypt s)^2/2)
    ?_ (k.near n) _
  simp only [billLoss,singing,fizz,dripLoss,Loss.smul_apply,Loss.owe_apply,min_self,← mul_assoc]
  exact z.post_cut (pickup_varnish _ _ j) ((h.dawn (ns_std _)).post hs low0_low) (by positivity)

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Cruise.Arrived

module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Slice
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Estimate with the positive potential

P8 A5. In large enough width, the reads of two apart slots have
meet bottom. Charges against this meet are bounded by the
positive potential referring to pairing against the reply.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

open OrderDual ArithmeticIntersections _root_.MeasureTheory Set

variable {K : Sky} {S : Static} {R : Arith} {k : Seat R K} {b : MountOp S R}
variable {F : Surface K S} {D : Deck k b F} {A : Alphabet}
variable {L X : Shape K}

open Filter Topology

private theorem occ_le (h : F.SlotLaw) (x : (F.slot L).Cut A) :
    ∀ᵐ z ∂K.κ, F.occ x z ≤ L.thick z := by
  let u := (⊤ : F.board.Cut A)
  have hx : x ≤ (F.reduce L).cut u := by simp [u]
  filter_upwards [h.occ_mono hx, h.occ_reduce L u] with z hz he
  have hr : rk u = 1 := by simp [u, h.board_rank]
  simpa [he, hr] using hz

/-- Reads of apart slots are disjoint if we go broad enough for
both jointly. Pass to their sum slot to see this using occupancy. -/
theorem apart_read [R.Coherent] (h : FurnaceData D)
    (ha : L.Apart X) (s : Side) (x : (F.slot L).Cut A) (y : (F.slot X).Cut A)
    {w} (hw : s.mass L.thick + s.mass X.thick < w) :
    (D s).read x w ⊓ (D s).read y w = ⊥ := by
  let Y : Shape K := ⟨s, L.thick + X.thick⟩
  have l : L.Starts Y := Eventually.of_forall fun z =>
    le_add_of_nonneg_right (X.thick.nonneg_apply z)
  have r : X.Starts Y := Eventually.of_forall fun z =>
    le_add_of_nonneg_left (L.thick.nonneg_apply z)
  let z := F.into l x ⊓ F.into r y
  have hz : F.occ z =ᵐ[K.κ] (0 : Profile K.G) := by
    filter_upwards [ha, h.slot.occ_mono (show z ≤ F.into l x from inf_le_left),
      h.slot.occ_mono (show z ≤ F.into r y from inf_le_right),
      h.slot.occ_into l x, h.slot.occ_into r y, occ_le h.slot x, occ_le h.slot y]
      with p hp hl hr hxl hyr hx hy
    refine le_antisymm ?_ ((F.occ z).nonneg_apply p)
    rcases hp with hp | hp
    · exact hl.trans (hxl.le.trans (hx.trans hp.le))
    · exact hr.trans (hyr.le.trans (hy.trans hp.le))
  have hw' : (s.form Y.thick).mass < w := by simpa [Y] using hw
  have g := h.good s
  rw [← g.read_into l hw', ← g.read_into r hw']
  change (_ ⊓ _ : k.Ink (b.r.tile A)) w = _
  rw [← g.read_inf]
  symm
  refine eq_of_le_of_rk_ge bot_le ?_
  rw [rk_bot, g.rk_read hw' z, ← s.mass_form]
  refine le_of_eq ((Profile.mass_eq_zero_iff _).mpr ?_)
  have e := (s.form_ae_eq ..).mpr hz
  rw [s.form_zero] at e
  exact e

variable {x : (F.slot L).Cut A} {ε : ℝ}

theorem Burn.bill_finite (h : Burn D x ε) : (F.fee L).bill x ≠ ⊤ :=
  ne_of_lt ((le_add_of_nonneg_right (EReal.coe_nonneg.mpr
    (mul_nonneg L.mass_nonneg L.otherMass_nonneg))).trans_lt
      (h.fuel.trans_lt (EReal.coe_lt_top ε)))


private theorem lower_algebra (g p d : ℝ) (U V J B : EReal)
    (hU : AddLECancellable U) (hJ : U ≤ J + p)
    (h : J + (g : EReal) ≤ U + V) (hV : V ≤ B + d) :
    (↑(g - (p + d)) : EReal) ≤ B := by
  rw [sub_add_eq_sub_sub, EReal.coe_sub]
  apply EReal.sub_le_of_le_add
  apply hU
  calc U + (↑(g - p) : EReal) ≤ (J + p) + ↑(g - p : ℝ) := add_le_add hJ le_rfl
       _ = J + g := by rw [add_assoc, ← EReal.coe_add, add_sub_cancel]
       _ ≤ _ := h.trans (add_le_add le_rfl hV)

theorem Burn.lower (h : Burn D x ε)
    (hx : X.Regular) (hs : X.side = L.side.flip) (ha : L.Apart X)
    (y : (F.slot X).Cut A) (g : ℝ)
    (hg : ∀ w : ℝ, X.mass + L.otherMass < w →
      Coupon ((D X.side).read x w) ((D X.side).read y w) g) :
    (↑(g - (L.mass * X.mass * (F.reply X x).pair (Score2.ind y)
        + ε + (X.mass + L.otherMass) * X.otherMass)) : EReal)
      ≤ (F.fee X).bill y := by
  let w₀ := X.mass + L.otherMass
  let p := L.mass * X.mass * (F.reply X x).pair (Score2.ind y) + ε

  have lim : Tendsto (fun w => g - (p + w * X.otherMass)) (𝓝[>] w₀)
      (𝓝 (g - (p + w₀ * X.otherMass))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.mul_const X.otherMass)))
  apply le_of_tendsto (EReal.tendsto_coe.mpr lim)
  filter_upwards [self_mem_nhdsWithin] with w hw
  change X.mass + L.otherMass < w at hw
  have hwX := (le_add_of_nonneg_right L.otherMass_nonneg).trans_lt hw
  have hwL : X.side.mass L.thick < w := by
    rw [hs]
    exact (le_add_of_nonneg_left X.mass_nonneg).trans_lt hw
  have hw' := X.mass_nonneg.trans_lt hwX
  have hj := h.envelopes.potential h.active x ε h.fuel X hx hs ha y hw
  refine lower_algebra _ _ _ _ _ _ _ ?_ hj ?_ (h.ht_le _ hx hwX y)
  · have hu := h.ht_le _ h.active.reg hwL x
    have h₁ := hu.trans_lt (EReal.add_lt_top h.bill_finite (EReal.coe_ne_top _))
    have h₂ := (show (⊥ : EReal) < 0 by simp).trans_le
      ((h.mech A).ht_nonneg hw' ((D X.side).read x w))
    rw [← EReal.coe_toReal h₁.ne h₂.ne']
    exact EReal.addLECancellable_coe _
  · refine le_trans ?_ (hg w hw)
    exact add_le_add (le_add_of_nonneg_right ((h.mech A).ht_nonneg hw' _)) le_rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

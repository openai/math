module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Slice
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Positive
public import OAI.MeasureTheory.Langlands.Accrues
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps

/-!
# Integrating the coarse estimate
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

open MeasureTheory.Langlands
open _root_.MeasureTheory Set

theorem accrues_bill {S : Static} {A : Alphabet} {X : Screen S} (p : Fee X)
    {Z : X.Flag A} (h : Z.InRange 0 1) :
    Accrues unitVol (fun t => p.bill (Z.ge t)) (p.pay Z) := by
  simpa [unitVol, Fee.toll] using p.toll_accrues (R := 0) (b := 1) (F := Z) (by rwa [neg_zero])

open ArithmeticIntersections
variable {K : Sky} {S : Static} {R : Arith} {k : Seat R K} {b : MountOp S R}
  {F : Surface K S} {D : Deck k b F} {A : Alphabet} {L X : Shape K}
  {x : (F.slot L).Cut A} {ε : ℝ}

namespace Burn

theorem range_reply (h : Burn D x ε) (X : Shape K) :
    (F.reply X x).InRange 0 1 :=
  (F.reduce X).flag_inRange (h.ignite.range_resp h.active x)

variable [R.Coherent]

theorem slices (h : Burn D x ε)
    (hr : X.Regular) (ha : L.Apart X) {u v : ℝ}
    (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u ≤ v) (C r : ℝ) (hn : 0 ≤ r) :
    ∃ (N : D.Negative x) (σ : ℝ → ℝ) (q : ℝ),
      (∀ᵐ t ∂volume.restrict (Ioc u v), Slice N ε t (σ t) X) ∧
      AddsTo (volume.restrict (Ioc u v)) (fun t => C + ε + r * σ t) q ∧
      q ≤ (v-u) * C + (1 + r/L.mass) * ε := by
  obtain ⟨N⟩ := h.envelopes.negative h.active x ε h.fuel
  obtain ⟨σ, hi, hi', hae⟩ := h.koszul h.active h.fuel N
  unfold IntegrableOn at hi
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hi hi' hae
  have sub := Ioc_subset_Ioc hu hv
  refine ⟨N,σ,_, ae_restrict_of_ae_restrict_of_subset sub
    (hae.mono fun t ht => ⟨h,ht,hr,ha⟩),
    (AddsTo.const _ _).add ((AddsTo.of_integrable
      (hi.mono_measure (Measure.restrict_mono sub le_rfl))).const_mul _), ?_⟩
  have l := (setIntegral_mono_set (s := Ioc u v) hi (hae.mono fun t ht => ht.nonneg)
    (Filter.Eventually.of_forall sub)).trans hi'
  rw [Measure.real, Measure.restrict_apply_univ, ← Measure.real,
    Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr huv)]
  rw [div_eq_mul_inv] at l ⊢
  linarith only [mul_le_mul_of_nonneg_left l hn,
    mul_le_mul_of_nonneg_right (show v-u ≤ 1 by linarith) h.nonneg]

theorem slices_crude (h : Burn D x ε)
    (hr : X.Regular) (ha : L.Apart X) {u v : ℝ}
    (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u ≤ v) :
    ∃ (N : D.Negative x) (σ : ℝ → ℝ) (q : ℝ),
      (∀ᵐ t ∂volume.restrict (Ioc u v), Slice N ε t (σ t) X) ∧
      AddsTo (volume.restrict (Ioc u v)) (fun t => crude L X ε (σ t)) q ∧
      q ≤ Surface.allowance L X ε (v-u) :=
  h.slices hr ha hu hv huv _ _ (L.side.mass_nonneg _)

theorem pay_reply (h : Burn D x ε)
    (hr : X.Regular) (ha : L.Apart X) :
    (F.fee X).pay (F.reply X x) ≤ ↑(Surface.allowance L X ε 1) := by
  obtain ⟨_,_,_,hae,a,l⟩ := h.slices_crude hr ha le_rfl le_rfl zero_le_one
  rw [sub_zero] at l
  exact ((accrues_bill _ (h.range_reply X)).mono_ae a.accrues
    (hae.mono fun t ht => ht.bill_le)).trans (EReal.coe_le_coe l)

end Burn
end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Rent
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Rust
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps
import OAI.MeasureTheory.Langlands.ReverseFatou

/-!
# Cross-axis cost bound
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open MeasureTheory.Langlands

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

open _root_.MeasureTheory Filter Topology

omit [Kit] in
private theorem fatou_cap {μ : Measure ℝ} {f : ℝ → EReal} {v : EReal}
    (hf : Accrues μ f v) (hf₀ : ∀ t, 0 ≤ f t)
    (g : NNReal → ℝ → ℝ) (hi : ∀ w, Integrable (g w) μ) (hg₀ : ∀ w t, 0 ≤ g w t)
    (h : ∀ t, limsup (fun w => -(g w t : EReal)) atTop ≤ -f t)
    {ε : ℝ} (hle : ∀ᶠ w in atTop, ∫ t, g w t ∂μ ≤ ε) :
    v ≤ ε := by
  have a := limsup_eIntegral_le_of_nonpos (μ := μ) (l := atTop)
    (F := fun w t => -(g w t : EReal)) (f := fun t => -f t)
    (fun w => (hi w).aemeasurable.coe_real_ereal.neg)
    (fun w => Eventually.of_forall fun t => by simpa using hg₀ w t)
    (Eventually.of_forall fun t => by simpa using hf₀ t)
    (Eventually.of_forall h)
  rw [hf.lower.eIntegral_neg,hf.eq] at a
  apply EReal.neg_le_neg_iff.mp
  refine le_trans ?_ a
  refine le_limsup_of_frequently_le ?_
  apply Eventually.frequently
  filter_upwards [hle] with w hw
  have k := Accrues.coe (hi w)
  rw [k.lower.eIntegral_neg,k.eq]
  exact EReal.neg_le_neg_iff.mpr (EReal.coe_le_coe_iff.mpr hw)

variable (x : L.Cut X i)

private theorem accrues :
    Accrues (ticks X.mass) (fun t => (L.toll s).bill ((L.flash x).ge t))
      ((L.toll s).pay (L.flash x)) := by
  have h := (L.toll s).toll_accrues (F := L.flash x) (R := 0) (b := X.mass)
    (by rw [neg_zero]; exact L.flash_range x)
  rwa [neg_zero,Fee.toll,zero_mul,EReal.coe_zero,add_zero] at h

private theorem limit_bill (t : ℝ) :
    limsup (fun w => -(L.surplus x w t : EReal)) atTop ≤
      -(L.toll X.side.flip).bill ((L.flash x).ge t) := by
  rw [bill]
  have k := (L.r X.side.flip).tendsto_sec_deficit (L.answer x t)
  change _ ≤ -(-T.d (L.r X.side.flip).y (L.answer x t))
  rw [← k.neg.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop (0 : NNReal)] with w hw
  exact EReal.neg_le_neg_iff.mpr (EReal.coe_le_coe_iff.mpr (L.surplus_ge x w hw t))

theorem cross (hx : X.Regular) {ε : ℝ} (he : L.base.fuel x ≤ ε) :
    (L.toll X.side.flip).pay (L.fire x) ≤ ↑(ε / X.mass : ℝ) := by
  have n := inv_nonneg.mpr X.mass_nonneg
  rw [fire,Fee.pay_scale _ _ n,div_eq_inv_mul,EReal.coe_mul]
  refine mul_le_mul_of_nonneg_left ?_ (EReal.coe_nonneg.mpr n)
  refine fatou_cap (L.accrues _ x) (fun _ => Fee.bill_nonneg ..)
    (L.surplus x) (L.integrable_surplus x) (L.surplus_nonneg x) (L.limit_bill x) ?_
  filter_upwards [eventually_gt_atTop (⟨X.otherMass,X.otherMass_nonneg⟩ : NNReal)] with w hw
  exact L.surplus_cap x w hx he hw

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

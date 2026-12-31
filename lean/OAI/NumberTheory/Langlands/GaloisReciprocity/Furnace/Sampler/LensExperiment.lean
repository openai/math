module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Sampler.Draw
import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.LensScope
import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Scope.Good.AllScope
import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Sampler.Resample
import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Reduction
import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.SignProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.ShotOps
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.PairInd

/-!
# The pressure bounds certify the lens experiment
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
open _root_.MeasureTheory Set

open Surface

variable {K : Sky} {S : Static} {F : Surface K S}
variable {A B : Alphabet} {P : F.Plan A} {δ : ℝ}

namespace Sampler
variable (σ : Sampler P δ) (h : F.Sound) (w : σ.Sample)

/-- Simple real errors covering both pressure estimates (n=1 lower, n=2 upper). -/
private def err (n ζ v ε : ℝ) : ℝ := n * ζ + (2/v) * ε

private theorem lower {fee : EReal} {c d r s ζ ε x p : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hd : 0 ≤ d) (hr : r ≤ ζ * c) (hz : ζ ≤ 1)
    (hε : c*d ≤ ε)
    (g : ↑p ≤ fee + ↑(c*s*x + ε + (s+d)*r : ℝ)) :
    ↑(p / (c*s) - x - err 1 ζ (c*s) ε : ℝ) ≤ ↑((c*s)⁻¹ : ℝ) * fee := by
  have hv := mul_pos hc hs
  have t : ↑(p - (c*s*x + ε + (s+d)*r) : ℝ) ≤ fee := by
    rw [EReal.coe_sub, EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
    exact g
  refine le_trans ?_ (mul_le_mul_of_nonneg_left t (EReal.coe_nonneg.mpr (inv_pos.mpr hv).le))
  rw [← EReal.coe_mul, EReal.coe_le_coe_iff, err]
  have hr' := hr.trans (mul_le_of_le_one_left hc.le hz)
  field_simp
  linarith [mul_le_mul_of_nonneg_left hr hs.le, mul_le_mul_of_nonneg_left hr' hd]

private theorem upper {fee : EReal} {c r s ζ ε x p k y E : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hr : r ≤ ζ * c) (hz : ζ ≤ 1)
    (he : E ≤ ζ * c * s) (hε : 0 ≤ ε)
    (hy : |y / (c*s) - k| ≤ ζ)
    (g : fee + ↑(c*s*x : ℝ) ≤ ↑(p + E + (c*s*k - y) + (1+r/c)*ε : ℝ)) :
    ↑((c*s)⁻¹ : ℝ) * fee ≤ ↑(p / (c*s) - x + err 2 ζ (c*s) ε : ℝ) := by
  have hv := mul_pos hc hs
  have t : fee ≤ ↑(p + 2*ζ*c*s + 2*ε - c*s*x : ℝ) := by
    rw [EReal.coe_sub, EReal.le_sub_iff_add_le]
    · refine g.trans (EReal.coe_le_coe_iff.mpr ?_)
      have h := (abs_le.mp hy).1
      field_simp at h
      have t := mul_le_mul_of_nonneg_right (((div_le_iff₀ hc).mpr hr).trans hz) hε
      linarith
    all_goals first | exact .inl (EReal.coe_ne_bot _) | exact .inl (EReal.coe_ne_top _)
  refine (mul_le_mul_of_nonneg_left t (EReal.coe_nonneg.mpr (inv_pos.mpr hv).le)).trans ?_
  rw [← EReal.coe_mul, EReal.coe_le_coe_iff, err]
  apply le_of_eq
  field_simp
  ring

private theorem meter_one {W : Screen S} {κ : Type} [Fintype κ] (L : Scope κ P W) :
    (L.meter σ).sum w (.refl A) (Score2.constant 1) = L.left σ w := by
  unfold Meter.sum Scope.left Scope.meter
  simp [Packet.tick, Packet.left, hit, Score.pair_constant]

variable {X : Shape K} {κ : Type} [Fintype κ] {D : κ → Shot} (t : P.Target δ X D)

private theorem meter (Z : (F.slot X).Flag A) :
    ((lensScope P X D).meter σ).sum w (.refl A) Z =
      F.pulse D (σ.partition w) (σ.x h w) Z / (P.c * X.mass) :=
  Lens.meter σ w _ _ _ (fun i => by rw [Rack.push_refl]; exact σ.proj h w i) _

include t

private theorem apart : (σ.source w).Apart X := by
  filter_upwards [(σ.partition w).ae, ae_all_iff.mpr (fun i => t.apart i (σ.pick w i))] with z e n
  refine or_iff_not_imp_right.mpr fun k => ?_
  exact e.trans (Finset.sum_eq_zero fun i _ => (n i).resolve_right k)

private theorem avg (n : ℝ) :
    σ.p.expect (fun w => err n (δ^4) (P.c * X.mass) (σ.allowance w)) ≤ (n+2)*δ^4 := by
  have hc := σ.valid.mass_pos
  have hs := t.pos
  unfold err
  rw [σ.p.expect_add, σ.p.expect_const, σ.p.expect_const_mul]
  field_simp
  linarith [σ.budget.trans t.budget]

include σ in
private theorem good : (lensScope P X D).Good δ :=
  Lens.good σ.valid t (fun _ _ _ => Shot.area_nonneg ..)

private theorem test (f : Port A B) (Z : (F.slot X).Flag B) (hz : Z.InRange 0 1) :
    ↑(((lensScope P X D).meter σ).sum w f Z -
      ((F.slot X).run f (F.reply X (σ.x h w))).pair Z -
      err 1 (δ^4) (P.c * X.mass) (σ.allowance w) : ℝ) ≤ pen (F.fee X) (P.c * X.mass) Z := by
  have hu : F.fuel ((F.slot _).push f (σ.x h w)) ≤ ↑(σ.allowance w) := by
    rw [Surface.fuel, Fee.bill_push]
    exact σ.fuel h w
  have q := (h.pressure (σ.active h w) _ _ hu
    X t.side t.reg (apart σ w t) t.short D t.spray _ (σ.partition w)
    (σ.reg w) (fun i => t.short_cell _ _)).1 Z hz
  rw [σ.mass, Surface.reply, h.resp_push (σ.active h w), Beam.flag_run] at q
  rw [Lens.meter σ w f (σ.partition w) ((F.slot _).push f (σ.x h w))
      (fun i => by
        rw [Beam.cut_push]
        exact congrArg ((F.slot _).push f) (σ.proj h w i))]
  refine lower σ.valid.mass_pos t.pos (σ.source w).otherMass_nonneg t.small
    (pow_le_one₀ σ.valid.pos.le σ.valid.lt.le) ?_ q
  unfold allowance
  linarith [σ.fees_nonneg w, mul_nonneg σ.valid.mass_pos.le (σ.source w).otherMass_nonneg]

private def lens_exp (t : P.Target δ X D) : Experiment σ.p δ ((lensScope P X D).meter σ)
    (fun w => F.reply X (σ.x h w)) (F.fee X) (P.c * X.mass) where
  m := fraction P
  lot := σ.lot
  low w := err 1 (δ^4) (P.c * X.mass) (σ.allowance w)
  high w := err 2 (δ^4) (P.c * X.mass) (σ.allowance w)
  rank := (h.slot_rank X).mpr t.pos
  pos := mul_pos σ.valid.mass_pos t.pos
  total := by rw [h.fee_total t.reg, ← mul_assoc]; exact t.energy
  low_exp := le_trans (avg σ t 1) (by norm_num)
  high_exp := le_trans (avg σ t 2) (by norm_num)
  range w := (F.reduce X).flag_inRange (σ.range h w)
  test w := test σ h w t
  self w := by
    have q := (h.pressure (σ.active h w) _ _ (σ.fuel h w)
      X t.side t.reg (apart σ w t) t.short D t.spray _ (σ.partition w)
      (σ.reg w) (fun i => t.short_cell _ _)).2
    rw [σ.mass] at q
    rw [meter σ h]
    refine upper σ.valid.mass_pos t.pos t.small (pow_le_one₀ σ.valid.pos.le σ.valid.lt.le)
      t.energy (σ.allowance_nonneg w) ?_ q
    rw [← meter, meter_one, σ.rank]
    exact (good σ t).left_err σ w
  lip i a u w n := by
    apply (good σ t).lip
    intro j
    have r : (D j).On (P.cell i a.1) X := ⟨t.spray.valid j,t.short_cell _ _,t.short⟩
    have d := lensReduction_right h.toSlotLaw h.toLensLaw r
    have e := d.d1_le (σ.y h u) (σ.y h w)
    rw [Beam.flag_comp, Beam.flag_comp] at e
    exact e.trans (σ.resample h u i w n)

theorem lens : Likely σ.p δ (fun w => (σ.draw h w).Hit δ X D) := by
  have rank := (h.slot_rank X).mpr t.pos
  have mean (w) : ((F.reduce X).flag (σ.y h w)).mean = Scope.leftMass σ w := by
    rw [(h.toSlotLaw.reduction X).mean, rank, one_mul, σ.mean, σ.rank]
    rfl
  have g := (good σ t).likely σ (lens_exp σ h t) mean
  have eq (w) : sign P.M (F.reply X (σ.x h w)) = (σ.draw h w).atSlot X :=
    (signing.flag (F.reduce X) σ.valid.radius (σ.y h w)).symm
  simp_rw [eq] at g
  exact g

end Sampler
end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

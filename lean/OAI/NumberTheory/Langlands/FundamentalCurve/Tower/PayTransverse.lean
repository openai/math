module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LevelPrice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.LevelFee
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MapPole
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.FrameBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.ScoresBasic
import OAI.NumberTheory.Langlands.LWireBasic

/-!
# Pool transverse pricing from FeeLift
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Shadow
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K]

namespace Level

variable (L : T.Level)

lemma wire_fee_lift (ℓ : B.R.TorsionLength) (he : ∀ (X : L.H.C) [Arith.IsTorsion X],
    ℓ ((L.horiz false).realize.c X) = L.transverse X)
    {X : B.R.NG} {f : Mor X X} (hf : L.WireRat f) :
    L.boiler.fee L.transverse f =
      (ℓ.pole (B.R.ofNG X).form (B.R.ofNG X).form (B.R.ng.map f)).toReal /
        L.wires.size X := by
  have h := (L.horiz false).realize.pole_arrow
    (t := ℓ) (ℓ := L.transverse) zero_le_one
    (fun Y _ => (he Y).trans (one_mul _).symm) (X := X) (Y := X) hf.down
  change ℓ.pole (B.R.ofNG X).form (B.R.ofNG X).form
    (B.R.ng.map (L.liftArrow (L.downArrow f))) = _ at h
  rw [hf.lift_down,ENNReal.ofReal_one,one_mul] at h
  rw [h]
  rfl

variable [T.FeeLift]

lemma wire_fee_tr (z : L.Z) {X : B.R.NG} {f : Mor X X} (hf : L.WireRat f) :
    L.boiler.fee L.transverse (L.wires.tr z f) = z.scale * L.boiler.fee L.transverse f := by
  let m := L.D.translate false z
  let P := (L.wire X).form
  let p := L.transverse.pole P P
  change (p (L.downArrow (L.liftArrow (m.arrow (L.downArrow f))))).toReal / _ =
    _ * ((p (L.downArrow f)).toReal / _)
  have h : p (m.arrow (L.downArrow f)) = ENNReal.ofReal z.scale * p (L.downArrow f) :=
    m.pole_arrow z.scale_pos.le (FeeLift.tr L z) (X := X) (Y := X) hf.down
  rw [L.down_liftArrow,h,ENNReal.toReal_mul,ENNReal.toReal_ofReal z.scale_pos.le,
    mul_div_assoc]

variable [L.CoreScores] [L.Running]

lemma wire_fee_strict {X : B.R.NG} {f : Mor X X} (hf : L.wires.Strict f) :
    L.boiler.fee L.transverse f = L.wires.height f / L.wires.size X := by
  have hd : (L.wire X).Strict (L.wire X) (L.downArrow f) := by
    rw [← L.strict_liftArrow,WireRat.lift_down hf.rat]
    exact hf
  have h : L.transverse.pole (L.wire X).form (L.wire X).form (L.downArrow f) =
      ENNReal.ofReal (L.wires.height f) :=
    (FeeLift.strict L hd).trans (L.boiler_valid.pole hf.rat)
  exact congrArg (· / _) ((congrArg ENNReal.toReal h).trans
    (ENNReal.toReal_ofReal (L.wires.score.height_nonneg hf.rat)))

variable [HavePricing] [Uncountable B.k] [B.model.Pencils]

lemma transverse_prices : L.TransversePrices := by
  have t := HavePricing.tariff L.transverse (FeeLift.bound L)
  have := L.priced.regular
  obtain ⟨hc,ha⟩ := L.carries_agrees L.transverse t
  change L.frame.Agrees L.boiler L.transverse L.transverseFee at ha
  refine ⟨t, ha, hc, ?_, ?_⟩
  · intro x hx
    obtain ⟨w,f,rfl⟩ := L.frame_good.cover x
    have p := L.frame_good.pres w
    have hf := p.strict_iff.mp hx
    exact (ha w f hf.rat).trans ((L.wire_fee_strict hf).trans
      ((div_eq_mul_inv ..).trans (p.height hf.rat).symm))
  · intro z x hx
    obtain ⟨w,f,rfl⟩ := L.frame_good.cover x
    have p := L.frame_good.pres w
    have hf := p.rat_iff.mp hx
    erw [p.tr z hf,ha w _ (L.wires.score.rat_tr z hf),ha w _ hf]
    exact L.wire_fee_tr z hf

end Level

public theorem feeLaw [HavePricing] [Uncountable B.k] [B.model.Pencils]
    [T.FeeLift] [∀ L : T.Level, L.CoreScores] [∀ L : T.Level, L.Running] :
    T.FeeLaw where
  prices L := L.transverse_prices
  sameFee L M x hx kx := by
    obtain ⟨ℓ,he⟩ := FeeLift.lift (T := T)
    obtain ⟨w,f,rfl⟩ := L.frame_good.cover x
    have hf := (L.frame_good.pres w).rat_iff.mp hx
    have kf : M.wires.score.rat f := (M.frame_good.pres w).rat_iff.mp kx
    exact (L.transverse_prices.agrees_transverseFee w f hf).trans
      ((L.wire_fee_lift ℓ (he L) hf).trans
        (((M.transverse_prices.agrees_transverseFee w f kf).trans
           (M.wire_fee_lift ℓ (he M) kf)).symm))

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

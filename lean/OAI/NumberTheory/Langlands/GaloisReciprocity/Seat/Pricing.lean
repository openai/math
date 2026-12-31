module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Concentration
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RankAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TransferAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ChargeTensorNeutral
import OAI.NumberTheory.Langlands.Sb.GradeCyl
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Extend
import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# Scalar slot pricing and the raw height law

P1's affine height theorem for regular profiles supplies prices in
a dense class. For the profiles used in P8 height calculations we also
have identification with sky energy by seat validity.
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections Arith OrderDual
open scoped NNReal ENNReal

variable {R : Arith} {K : Sky} {S : Seat R K} {F : Profile K.G} {w k : ℝ}

@[expose]
public def Quote (S : Seat R K) (F : Profile K.G) (k : ℝ) : Prop :=
  ∀ w, F.mass < w →
    -(S.t.T w).d (S.l.kernel w F) = ↑(k + (w-F.mass)*F.moment : ℝ)

namespace Valid
variable (s : S.Valid)
include s

private lemma quote_sky (h : K.Regular F) : S.Quote F (K.energy F).toReal := by
  intro w hw
  rw [s.height _ h hw, EReal.coe_add, EReal.coe_ennreal_toReal h.2]

public lemma quote_regular [R.Ambient] [HaveTapeTransfer] (h : S.l.Regular F) :
    ∃ k, S.Quote F k := by
  refine ⟨(S.l.energy F.signal).toReal, fun w hw => ?_⟩
  have h0 := F.mass_nonneg.trans hw.le
  have eq := s.phase.affine F w hw
  rw [KernelSource.height_of_nonneg _ h0] at eq
  change (-(S.t.T w).d (S.l.kernel w F)).toENNReal / ENNReal.ofReal S.t.mult = _ at eq
  rw [s.mult, ENNReal.ofReal_one, div_one] at eq
  rw [← EReal.coe_toENNReal (EReal.neg_nonneg.mpr ((s.phase.tape.neutral h0).nonpos _)),
    eq, energyHeight, EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal,
    max_eq_left (mul_nonneg (sub_nonneg.mpr hw.le) F.moment_nonneg),
    EReal.coe_add, EReal.coe_ennreal_toReal ((s.phase.energy_ne_top F).mpr h), add_comm]

private lemma fee_base (hw : 0 ≤ w) (C : R.Bundle) :
    (S.ET C w).deg = w*C.deg := by
  have e : (S.ET C w).deg = (S.t.T w).rank * C.deg + (S.t.T w).deg * C.rank := by
    rw [Bundle.rank_eq_rk, Bundle.rank_eq_rk]
    exact R.deg_tensor ..
  rw [e, s.phase.tape.rank hw, s.mult, one_mul, (s.phase.tape.neutral hw).deg, zero_mul, add_zero]

private lemma ht_zero {C : R.Bundle} (hc : C.Neutral) (F : Profile K.G) (w : ℝ) (hw : F.mass < w) :
    S.ht C w ⊥ = 0 := by
  rw [ht_bot, s.fee_base (F.mass_nonneg.trans hw.le), hc.deg, mul_zero, neg_zero, EReal.coe_zero]

variable [R.Ambient] [HaveTapeRank] [ChargeTensorAPI]

private lemma cost (q : S.Quote F k) (C : R.Bundle) (hw : F.mass < w) :
    S.ht C w (S.slot C w F) =
      ↑((k+(w-F.mass)*F.moment)*C.rank - C.deg*(w-F.mass) : ℝ) := by
  have d : (S.t.T w).d (S.l.kernel w F) = ↑(-(k+(w-F.mass)*F.moment) : ℝ) := by
    rw [EReal.coe_neg, ← q w hw, neg_neg]
  rw [ht, slot, ofDual_toDual, ← Sb.tensor_top, Bundle.d_tensor_all,
    d, Bundle.d_top, Sb.rk_top, s.phase.interpolates (F.mass_nonneg.trans hw.le),
    max_eq_left (sub_nonneg.mpr hw.le), s.mult, one_mul,
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_neg, EReal.coe_eq_coe_iff]
  rw [neg_mul, neg_add, neg_neg, ← sub_eq_add_neg]
  rfl

public lemma priced (q : S.Quote F k) (C : R.Bundle) : S.Priced C F := by
  refine ⟨(k-F.mass*F.moment)*C.rank + F.mass*C.deg, fun w hw => ?_⟩
  rw [s.cost q C hw, ht_bot, s.fee_base (F.mass_nonneg.trans hw.le), ← EReal.coe_add]
  congr 1
  ring

private lemma cost_draw (q : S.Quote F k) {C : R.Bundle} (hc : C.Neutral)
    (X : C.Cutᵒᵈ) (hx : C.d X.ofDual = 0) (hw : F.mass < w) :
    S.ht C w (S.draw C F X w) = ↑((k+(w-F.mass)*F.moment)*rk X : ℝ) := by
  have r : C.Rational X.ofDual := Bundle.d_ne_bot.mp (by simp [hx])
  have z : r.subbundle.deg = 0 :=
    EReal.coe_eq_coe_iff.mp (r.d_eq_subbundle.symm.trans hx)
  have rk_sub : r.subbundle.rank = rk X.ofDual := rfl
  have rk_quot : r.quotBundle.rank = rk X := by
    have h := rk_dual X.ofDual
    change rk X = C.rank - rk X.ofDual at h
    rw [h, r.ses.rank, rk_sub, add_sub_cancel_left]
  rw [ht]
  change -(S.ET C w).d ((S.l.kernel w F).boxPlus X.ofDual) = _
  rw [Sb.boxPlus_projR]
  rw [(r.ses.left (S.t.T w)).d_pull,
    s.fee_base (F.mass_nonneg.trans hw.le), z, mul_zero, EReal.coe_zero, zero_add]
  change S.ht r.quotBundle w (S.slot r.quotBundle w F) = _
  rw [s.cost q r.quotBundle hw, rk_quot, r.quotBundle_deg, hc.deg, z, sub_zero, zero_mul, sub_zero]

public lemma heightLaw (g : S.ReadLaw) : S.HeightLaw where
  slot C hc F hf _ hw := by
    rw [s.cost (s.quote_sky hf) C hw, hc.deg, zero_mul, sub_zero, add_mul]
  affine C hc _ hf _ hx _ hw :=
    (s.priced (s.quote_sky hf) C).affine s g (s.ht_zero hc _) hx hw
  lower C hc _ hf _ hq ha _ _ _ hu _ hr he _ hk lo _ _ hv hw le :=
    (s.priced (s.quote_sky hf) C).lower s g (s.ht_zero hc _) hu hr he hk lo hq ha hv hw le
  xi_draw C hc _ hf _ hx := by
    rename_i F X
    let r : ℝ≥0 := ⟨rk X, (rk_emit_bot _).symm.trans_le (rk_mono bot_le)⟩
    have m : (S.occ C F (S.draw C F X)).moment = rk X * F.moment :=
      (moment_eq (G := r • F) (g.occ_draw ..)).trans (Profile.moment_smul ..)
    rw [xi]
    rw [s.cost_draw (s.quote_sky hf) hc _ hx (lt_add_one _), m, ← EReal.coe_sub]
    congr 1
    ring

end Valid
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

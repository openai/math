module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Echo
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.Analysis.Langlands.Growth.Tropical
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps

/-!
# Sheltering activation fees

Use excess monotonicity (§72.10) to compare reply costs on working slots
to a thicker but low-energy majorant (tiny energy). Convert to safe
accounting on the symmetrically rescaled reply, our clipped flare surrogate.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
open Real Tiles Tiles.Stage

variable {K : Sky} {S : Static} {c : Tempo} {F : Surface K S} {C : Climate S}
  {f : Frame c K} {s : Side} {b : Band}


namespace Venue

variable (v : Venue F C f b)
include v

lemma thick_upper (t : Side) (z : K.Z) : (f.X t b).thick z ≤ c.z 10 := by
  by_cases hz : (f.X t b).thick z = 0
  · rw [hz]; exact (c.z_pos _).le
  · have hz' := f.ribbon.mem_support hz
    have he : exp (Band.coeff t * z.1.toAdd) ≤ exp c.T := by
      have hl : -c.T ≤ z.1.toAdd :=
        (abs_le.mp v.fits.time).1.trans hz'.1.1.le
      cases t
      · simpa [Band.coeff] using one_le_exp v.big.Tpos.le
      · simpa [Band.coeff] using exp_le_exp.mpr (neg_le.mp hl)
    rw [Frame.X, f.ribbon.thick_of_mem v.band _ hz']
    tropical unfold [Tempo.z] [he, f.ribbon.D.le, f.ribbon.D.pos,
      Tempo.Big.mass_bnd v.fits, Tempo.Big.w_inv v.fits.width, v.band.wp, v.big.stock]


lemma shelter (s t : Side) :
    ∃ Y : Shape K, (f.X t b).Starts Y ∧ (f.bank s).Apart Y ∧ Y.Regular ∧
      Y.energy ≤ c.z (-100000000) ∧ ∀ i : Side, i.mass Y.thick ≤ c.z 100 := by
  have hmt : c.M ≤ c.T := by tropical [v.big.stock]
  obtain ⟨g, rg, lower, gm, gn, gs, ge⟩ :=
    v.ready.tiny (c.horizon / 2) (show c.M ≤ _ by linarith [v.big.far, v.big.T_one]) b.t
  let a : NNReal := ⟨c.z 10, (c.z_pos _).le⟩
  let Y : Shape K := ⟨t, a • g⟩
  have y (z) : Y.thick z = c.z 10 * g z := Profile.smul_apply ..
  refine ⟨Y, .of_forall fun z => ?_, .of_forall fun z => ?_,
    v.ready.energy.regular_smul _ rg, ?_, ?_⟩
  · by_cases h : (f.X t b).thick z = 0
    · rw [h]; exact Y.thick.nonneg _
    · have hz := (f.ribbon.mem_support h).1
      rw [y]
      exact (v.thick_upper t z).trans (le_mul_of_one_le_right (c.z_pos _).le
        (lower z ⟨hz.1.le, hz.2.trans (by linarith [v.band.ws])⟩))
  · refine or_iff_not_imp_left.mpr (fun hz => ?_)
    obtain ⟨hl, hu⟩ := (f.ribbon.mem_support hz).1
    rw [y]
    apply mul_eq_zero_of_right
    by_contra h
    cases s <;> simp [Tempo.fuel, Tempo.flank] at hl hu <;>
      linarith [abs_le.mp (gs _ h), abs_le.mp v.fits.time, v.big.far, v.big.T_one]

  · change (K.energy (a • g)).toReal ≤ _
    rw [v.ready.energy.smul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal]
    have : exp (b.t - 100 * (c.horizon / 2)) ≤ c.z (-1000000000) := by
      rw [Tempo.z_exp]
      apply exp_le_exp.mpr
      have hh : c.horizon = 10^9 * (c.M^10 * c.T) := rfl
      push_cast
      linarith [v.big.far, v.big.T_one, (abs_le.mp v.fits.time).2]
    tropical unfold [Tempo.z] [this, ge, show (a:ℝ) = c.z 10 by rfl, v.big.stock]
  · have he : exp b.t ≤ exp c.T := exp_le_exp.mpr (abs_le.mp v.fits.time).2
    rintro (_ | _) <;> simp [Y, show (a:ℝ) = c.z 10 by rfl] <;>
      tropical unfold [Tempo.z, Tempo.M] [he, gm, gn, v.big.stock]

end Venue

variable {A : Alphabet} {D : ℝ}

lemma addConst_eq {X : Rack} (x : X.Flag A) (t : ℝ) :
    x.addConst t = x + Score2.constant t :=
  Score2.ext (congrArg Score.ge (x.addConst_eq_add t))

lemma Setup.flare_slot (h : Setup F C f) (x : f.Fire s S A) (Y : Shape K) :
    (F.reduce Y).flag (h.flare x) =
      ((F.reply Y (h.spark x)).scale (2*c.depth)).addConst (-c.depth) := by
  rw [h.flare_eq, Surface.out, ← addConst_eq, Beam.flag_addConst, Beam.flag_scale]
  rfl

lemma Setup.pay_flare_tiny (h : Setup F C f) (x : f.Fire s S A)
    {Y : Shape K} (ha : (f.bank s).Apart Y) (hr : Y.Regular)
    (he : Y.energy ≤ c.z (-100000000)) (hm : ∀ i : Side, i.mass Y.thick ≤ c.z 100) :
    (F.fee Y).pay ((F.reduce Y).flag (h.flare x)) ≤ ↑(c.z (-1000000)) := by
  have hn : 0 ≤ 2*c.depth := by tropical [c.depth_pos]
  let r := h.ready.sound.toResponseLaw
  have hb : (F.reply Y (h.spark x)).Bounded :=
    (F.reduce Y).flag_bounded (r.range_resp (h.bank s) _).bounded
  rw [h.flare_slot, Fee.pay_addConst, Fee.pay_scale _ _ hn, h.slot.fee_total hr]
  · have := r.pay_reply (h.bank s) _ _ (h.fuel_ok x) Y hr ha
    refine (add_le_add_left (mul_le_mul_of_nonneg_left this
      (EReal.coe_nonneg.mpr hn)) _).trans ?_
    rw [← EReal.coe_mul, ← EReal.coe_add]
    apply EReal.coe_le_coe
    apply (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr c.depth_pos.le) Y.energy_nonneg)).trans
    unfold Surface.allowance
    tropical unfold [Tempo.depth, Tempo.z] [he, hm (f.bank s).side, hm (f.bank s).side.flip,
      h.bank_mass s, h.big.stock]
  · exact hb.scale _

namespace Venue
variable (v : Venue F C f b)
include v

lemma pay_flare (t : Side) {x : f.Fire s S A} (hx : ∀ i, Tail (x i) D) (hD : 1 ≤ D) :
    (F.fee (f.X t b)).pay ((F.reduce _).flag (v.flare x)) ≤
      ↑(10*D * (b.vol t * c.rate b 0) : ℝ) := by
  obtain ⟨Y, m, ha, hr, he, hm⟩ := v.shelter s t
  refine (v.ready.excess.pay_le m (v.reg v.band _) hr (v.range_flare x).bounded).trans ?_
  apply (add_le_add_left (v.pay_flare_tiny x ha hr he hm) _).trans
  rw [← EReal.coe_add]
  apply EReal.coe_le_coe
  apply (add_le_add_right (le_abs_self _) _).trans
  rw [abs_mul]
  have hl : c.z (-1000000) ≤ b.vol t * c.rate b 0 := by
    tropical unfold [Tempo.z] [v.big.vol_bnd v.fits t, v.big.stock, c.m_rate v.band (le_refl 0)]
  have e : |(f.X t b).energy - Y.energy| ≤ b.vol t * c.rate b 0 := by
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · exact (sub_le_self _ Y.energy_nonneg).trans (v.good.energy _ _ v.band).2
    · apply (sub_le_self _ (f.X t b).energy_nonneg).trans
      tropical unfold [Tempo.z] [he, hl, v.big.stock]
  tropical [hl, e, (abs_mean _).trans (v.tail_flare hx).size, hD]

lemma safe_flare (t : Side) {x : f.Fire s S A} (hx : ∀ i, Tail (x i) D) (hD : 1 ≤ D) :
    Safe (F.fee (f.X t b)) (b.vol t * c.rate b 0) (100*D)
      ((F.reduce _).flag (v.flare x)) := by
  have h := v.slope v.band t
  have u := Tail.flag (v.slot.reduction (f.X t b)) (v.tail_flare hx)
  refine ⟨h.nonneg, by tropical [hD], u.mono (by tropical [hD]), ?_⟩
  apply (h.clipped_of_bounded u.size (by tropical [hD])
    ((F.reduce _).flag_bounded (v.range_flare x).bounded) (v.pay_flare t hx hD)).mono
  tropical [h.nonneg, hD]

/-- Budget target for literals. -/
lemma target_echo (t : Side) {x : f.Fire s S A} (hx : ∀ i, Tail (x i) (c.M^100))
    {R : ℝ} (hr : Radius c R) :
    f.Target F t b 0 R ((F.reduce _).flag (v.echo x)) := by
  have h := v.safe_flare t hx (by tropical [v.big.stock])
  have d := (v.slot.reduction (f.X t b)).dist_le (v.echo x) (v.flare x)
  rw [dist_comm (v.echo x)] at d
  refine ((h.proxy (div_pos hr.pos (by norm_num : (0:ℝ)<4))).transfer
    (d.trans (v.dist_flare hx))).mono le_rfl ?_ ?_
  · tropical [v.cash t hr]
  · tropical unfold [Tempo.depth, Tempo.z] [hr.pos, hr.upper, v.big.stock]

end Venue

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular

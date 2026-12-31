module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Ribbon
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.RectangularProfile

/-! Unit conversions in a band. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open Angular Tiles Real Set TimeGroup _root_.MeasureTheory

namespace Tiles.Band

/-- Conversion from slot-ranking mass units to low mass units. -/
def basis (b : Band) (s : Side) : ℝ := exp (coeff s * b.t)

theorem basis_pos (b : Band) (s : Side) : 0 < b.basis s := Real.exp_pos _

variable {b : Band}

theorem vol_eq (b : Band) (s : Side) :
    b.vol s = exp b.t * (b.basis s * b.m)^2 := by
  cases s
  · simp [basis, coeff, vol, other]; ring
  · simp [basis, coeff, vol, other, exp_neg]
    field_simp

theorem Good.log_bound (hb : b.Good) : 1 ≤ -log b.w := by
  rw [le_neg, log_le_iff_le_exp hb.wp]
  rw [exp_neg, ← one_div]
  apply hb.ws.trans
  gcongr
  -- exp 1 ≤10
  have h : exp (1/2) ≤ 2 := by
    rw [← inv_inv (exp _), ← exp_neg]
    apply (inv_le_comm₀ (exp_pos _) (by norm_num)).mpr
    linarith [Real.add_one_le_exp (-(1/2))]
  have e : exp 1 = exp (1/2) * exp (1/2) := by rw [← exp_add]; norm_num
  rw [e]
  nlinarith [exp_pos (1/2)]

variable {K : Sky}

theorem gap_low_le (b : Band) (s : Side) {f g : Profile K.G}
    (hg : g.toFun ≤ᵐ[K.κ] f.toFun)
    (hf : ∀ᵐ z ∂K.κ, f z ≠ 0 → b.t ≤ z.1.toAdd) :
    f.mass - g.mass ≤ b.basis s * (s.mass f - s.mass g) := by
  cases s
  · simp [basis, coeff]
  simp only [basis, coeff, neg_one_mul, Side.mass_high, Profile.moment_eq_mass_weight, Profile.mass]
  rw [← integral_sub f.integrable g.integrable,
    ← integral_sub (f.weight _).integrable (g.weight _).integrable, ← integral_const_mul]
  apply integral_mono_ae (f.integrable.sub g.integrable)
    (((f.weight _).integrable.sub (g.weight _).integrable).const_mul _)
  filter_upwards [hg, hf] with z hz h
  change f z - g z ≤ exp (-b.t) * ((f.weight 1) z - (g.weight 1) z)
  simp only [Profile.weight_apply, one_mul]
  rw [← mul_sub, ← mul_assoc, ← exp_add]
  rcases hz.eq_or_lt with he|hlt
  · simp [he]
  · exact le_mul_of_one_le_left (sub_nonneg.mpr hz)
      (one_le_exp_iff.mpr (by linarith only [h ((g.nonneg z).trans_lt hlt).ne']))

theorem low_le (b : Band) (s : Side) {f : Profile K.G}
    (hf : ∀ᵐ z ∂K.κ, f z ≠ 0 → b.t ≤ z.1.toAdd) :
    f.mass ≤ b.basis s * s.mass f := by
  simpa using b.gap_low_le s (g := 0) (Filter.Eventually.of_forall f.nonneg) hf

theorem Good.high_le (hb : b.Good) {f : Profile K.G}
    (hf : ∀ᵐ z ∂K.κ, f z ≠ 0 → z.1.toAdd ≤ b.t + b.w) :
    f.moment ≤ (2 * exp b.t) * f.mass := by
  rw [Profile.moment_eq_mass_weight, Profile.mass, Profile.mass, ← integral_const_mul]
  refine integral_mono_ae (f.weight 1).integrable (f.integrable.const_mul _) ?_
  filter_upwards [hf] with z hz
  simp only [Profile.weight_apply, one_mul]
  by_cases h : f z = 0
  · simp [h]
  apply mul_le_mul_of_nonneg_right _ (f.nonneg z)
  apply (exp_le_exp.mpr (hz h)).trans
  rw [add_comm, exp_add]
  gcongr
  rw [← inv_inv (exp _), ← exp_neg]
  apply (inv_le_comm₀ (exp_pos _) (by norm_num)).mpr
  linarith [hb.ws, Real.add_one_le_exp (-b.w)]

end Tiles.Band

namespace Angular.Ribbon

variable {K : Sky} (r : Ribbon K) {b : Band}

theorem slot_mass_eq (hb : b.Good) (s : Side) : (r.slot s b).mass = b.m := by
  let f : Profile K.G := Profile.bar b.t (b.t+b.w)
    r.clopen.isOpen.measurableSet (r.D.factor*b.m/b.w)
  have he : f.mass = b.m := by
    have hp := hb.wp
    have hm := hb.mp
    have hd := r.D.pos
    rw [Profile.mass_bar, prob, add_sub_cancel_left, max_eq_left hp.le, max_eq_left (by positivity)]
    field_simp
  simp only [Shape.mass, side_slot]
  change s.mass (f.weight (Band.coeff s)) = b.m
  cases s
  · simpa [Band.coeff]
  · rw [Side.mass_high, Profile.moment_eq_mass_weight]
    simpa [Band.coeff]

theorem slot_other_le (hb : b.Good) (s : Side) :
    (r.slot s b).otherMass ≤ 2 * b.other s := by
  rw [Shape.otherMass, side_slot]
  cases s with
  | low =>
    change (r.slot .low b).thick.moment ≤ 2 * (exp b.t * b.m)
    rw [← mul_assoc, ← r.slot_mass_eq hb .low]
    exact hb.high_le ((r.inBand ..).mono fun _ h hz ↦ (h hz).2)
  | high =>
    refine (b.low_le .high ((r.inBand ..).mono fun _ h hz ↦ (h hz).1)).trans ?_
    change b.basis .high * (r.slot .high b).mass ≤ _
    rw [r.slot_mass_eq hb]
    simpa [Band.basis, Band.coeff, Band.other] using
      show b.other .high ≤ 2 * b.other .high from by linarith [hb.other_pos .high]

end Angular.Ribbon
end OAI.NumberTheory.Langlands.GaloisReciprocity

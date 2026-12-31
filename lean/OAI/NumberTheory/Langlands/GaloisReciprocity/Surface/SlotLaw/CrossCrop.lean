module

public import OAI.NumberTheory.Langlands.ScoreSpace
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotLaw
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.Pay
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Transmission
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.Analysis.Langlands.Growth.Tropical

/-!
# Crop between arbitrary rankings

Fee control and (in a short band without a huge change of thickness)
metric control. Does not assume the side stays fixed.
-/

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.SlotLaw

open MeasureTheory.Langlands

open _root_.MeasureTheory

variable {K : Sky} {S : Static} {F : Surface K S} (h : F.SlotLaw)
variable {X Y : Shape K} {A : Alphabet}

include h

theorem bill_crop_cross (m : Y.Starts X) (hY : Y.Regular) (hX : X.Regular)
    (u : (F.slot X).Cut A) :
    (F.fee Y).bill ((F.crop m).cut u) ≤
      (F.fee X).bill u + ↑(Y.energy + X.mass * X.otherMass : ℝ) := by
  let v := (F.crop m).cut u
  let adjust (w : (F.slot Y).Cut A) :=
    - (Y.otherMass * F.len w) + X.otherMass * F.len (F.into m w)
  have e (w : (F.slot Y).Cut A) :
      (F.fee X).bill (F.into m w) = (F.fee Y).bill w + ↑(adjust w) := by
    dsimp only [adjust]
    rw [EReal.coe_add, ← add_assoc, EReal.coe_neg, ← sub_eq_add_neg,
      ← Surface.xi, ← h.xi_into m hY hX w, Surface.xi, EReal.sub_add_cancel]
  have ea : adjust ⊤ ≤ X.mass * X.otherMass + adjust v := by
    have hl : - (Y.otherMass * F.len (⊤ : (F.slot Y).Cut A)) ≤ - (Y.otherMass * F.len v) :=
      neg_le_neg (mul_le_mul_of_nonneg_left (F.len_mono le_top) Y.otherMass_nonneg)
    have hu := F.len_mono (le_top (a := F.into m (⊤ : (F.slot Y).Cut A)))
    rw [h.len_top] at hu
    unfold adjust
    linarith [mul_le_mul_of_nonneg_left hu X.otherMass_nonneg,
      mul_nonneg X.otherMass_nonneg (F.len_nonneg (F.into m v))]

  apply (EReal.addLECancellable_coe (adjust v)).add_le_add_iff_right.mp
  rw [← e, h.into_crop, inf_comm]
  apply (le_add_of_nonneg_left ((F.fee X).bill_nonneg _)).trans
  apply ((F.fee X).bill_submod ..).trans
  rw [e, Fee.bill_top, h.fee_total hY, EReal.coe_add Y.energy]
  simp only [add_assoc]
  exact add_le_add le_rfl (add_le_add le_rfl (by simpa using EReal.coe_le_coe ea))

theorem toll_crop_cross (m : Y.Starts X) (hY : Y.Regular) (hX : X.Regular)
    {R : ℝ} (hR : 0 ≤ R) {u : (F.slot X).Flag A} (hu : u.InRange (-R) R) :
    (F.fee Y).toll R ((F.crop m).flag u) ≤
      (F.fee X).toll R u + ↑(2*R * (Y.energy + X.mass * X.otherMass) : ℝ) := by
  have a (x : ℝ) : Accrues (volume.restrict (Set.Ioc (-R) R)) (fun _ => ↑x) ↑(2*R*x : ℝ) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (-R) R)) :=
      isFiniteMeasure_restrict.mpr (by simp)
    simpa [Real.volume_real_Ioc, two_mul, max_eq_left (add_nonneg hR hR)] using
      Accrues.coe (integrable_const (μ := volume.restrict (Set.Ioc (-R) R)) x)
  apply ((F.fee Y).toll_accrues ((F.crop m).flag_inRange hu)).mono
    (((F.fee X).toll_accrues hu).add (a _))
  intro t
  dsimp only
  rw [Beam.ge_flag]
  exact h.bill_crop_cross m hY hX _

omit h

open Real Filter

private noncomputable def ruler (s : Side) (a : ℝ) : ℝ :=
  match s with
  | .low => 1
  | .high => exp a

private lemma ruler_pos (s : Side) (a : ℝ) : 0 < ruler s a := by
  cases s <;> simp [ruler, exp_pos]

private lemma bands {a : ℝ} (ha : X.InBand a (a + 1/10)) (s : Side)
    {f g : Profile K.G} (hfg : f.toFun ≤ᵐ[K.κ] g.toFun) (hg : g.toFun ≤ᵐ[K.κ] X.thick.toFun) :
    ruler s a * (Side.low.mass g - Side.low.mass f) ≤ s.mass g - s.mass f ∧
      s.mass g - s.mass f ≤ 3 * ruler s a * (Side.low.mass g - Side.low.mass f) := by
  cases s
  · rw [ruler, one_mul, mul_one]
    exact ⟨le_rfl, by linarith [Side.low.mass_mono hfg]⟩
  let L : NNReal := ⟨exp a, (exp_pos _).le⟩
  let U : NNReal := ⟨3 * exp a, by positivity⟩
  have el : (L:ℝ) = exp a := rfl
  have eu : (U:ℝ) = 3 * exp a := rfl
  have hi : ∀ᵐ z ∂K.κ,
      (L • g + f.weight 1) z ≤ (g.weight 1 + L • f) z ∧
      (g.weight 1 + U • f) z ≤ (U • g + f.weight 1) z := by

    filter_upwards [ha, hfg, hg] with z ht hf hg
    simp only [Profile.add_apply, Profile.weight_apply, Profile.smul_apply, el, eu, one_mul]
    rcases hf.eq_or_lt with e|e
    · rw [e]; exact ⟨(add_comm ..).le, (add_comm ..).le⟩
    have hz := ht ((f.nonneg_apply z).trans_lt (e.trans_le hg)).ne'
    have hu : exp z.1.toAdd ≤ 3 * exp a := by
      apply (exp_le_exp.mpr hz.2).trans
      rw [exp_add, mul_comm]
      gcongr
      exact (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
    constructor
    · linarith only [mul_nonneg (sub_nonneg.mpr (exp_le_exp.mpr hz.1)) (sub_nonneg.mpr hf)]
    · linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hf)]
  have lo := Side.low.mass_mono (hi.mono fun _ h => h.1)
  have up := Side.low.mass_mono (hi.mono fun _ h => h.2)
  simp only [Side.mass_add, Side.mass_smul, el, eu, Side.mass_low] at lo up
  simp only [ruler, Side.mass_low, Side.mass_high, Profile.moment_eq_mass_weight]
  constructor <;> linarith only [lo, up]

private lemma band_mass {a : ℝ} (ha : X.InBand a (a + 1/10)) :
    ruler X.side a * Side.low.mass X.thick ≤ X.mass ∧
      X.mass ≤ 3 * ruler X.side a * Side.low.mass X.thick := by
  have he : (0 : Profile K.G).toFun ≤ᵐ[K.κ] X.thick.toFun := .of_forall X.thick.nonneg_apply
  simpa [Shape.mass] using bands ha X.side he (by rfl)

include h

/-- No side condition; `m` need not preserve ranking. -/
theorem dist_crop_cross (m : Y.Starts X)
    (hX : X.Short) (hy : 0 < Y.mass)
    (hc : ∀ᵐ z ∂K.κ, X.thick z ≤ 4 * Y.thick z) (x y : (F.slot X).Flag A) :
    dist ((F.crop m).flag x) ((F.crop m).flag y) ≤ 10 * dist x y := by
  suffices ht : ∀ A, RankBound ((F.crop m).cut (A := A)) 100 by
    apply le_of_sq_le_sq _ (by positivity)
    simpa [mul_pow, show (10:ℝ)^2 = 100 from by norm_num] using
      (Beam.Thin.single (by norm_num) ht).dist_sq_le x y
  obtain ⟨a, ha⟩ := hX
  have hb := ha.starts m
  have hw : Side.low.mass X.thick ≤ 4 * Side.low.mass Y.thick := by
    have e : X.thick.toFun ≤ᵐ[K.κ] ((4:NNReal) • Y.thick).toFun := by
      filter_upwards [hc] with z hz
      simpa using hz
    simpa only [Side.mass_smul, NNReal.coe_ofNat] using Side.low.mass_mono e
  intro A u v huv
  let w := (F.crop m).cut u
  let z := (F.crop m).cut v
  have hwz := h.occ_mono (show w ≤ z from (F.crop m).monotone huv)
  have lo := (bands hb X.side hwz (h.occ_le z)).1
  have hi := (bands hb Y.side hwz (h.occ_le z)).2
  rw [← h.len_eq, ← h.len_eq, len, len, ← mul_sub] at hi
  have hl :
      X.side.mass (F.occ z) - X.side.mass (F.occ w) ≤ X.mass * (rk v - rk u) := by
    rw [← X.side.mass_congr (h.occ_into m z), ← X.side.mass_congr (h.occ_into m w),
      ← h.len_eq, ← h.len_eq, h.into_crop, h.into_crop, mul_sub, ← len, ← len]
    let t : (F.slot X).Cut A := F.into m ⊤
    linarith [F.len_mod t u, F.len_mod t v, F.len_mono (show t ⊔ u ≤ t ⊔ v from
      sup_le_sup_left huv _)]
  tropical [hw, hi, lo.trans hl, (band_mass ha).2, (band_mass hb).1, hy,
    sub_nonneg.mpr (rk_mono huv), X.mass_nonneg, Side.low.mass_nonneg X.thick,
    ruler_pos X.side a, ruler_pos Y.side a]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.SlotLaw

module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Sound
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.HalfOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.HalfDensity
import OAI.NumberTheory.Langlands.GaloisReciprocity.ShotOps
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.RectLayer

/-!
# Depth correlation and half-depth test

* Slot flags on independent factors have nonnegative pair if one is centered;
  upper bound from pairing that one with the half-depth sign.
* After specializing to lens this pair is still nonnegative.
* The specialized half-depth sign is orthogonal to all flags from opposite side.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Sound

open MeasureTheory.Langlands

variable {K : Sky} {S : Static} {F : Surface K S}
  {X Y : Shape K} {A B C : Alphabet} {d : Shot}

private def spray (d : Shot) (Y : Shape K) (z : K.Z) : ℝ :=
  d.factor * ∫ k, Y.thick (z * d.jump K k) ∂haarProb K.G

private theorem spray_measurable (d : Shot) (Y : Shape K) : Measurable (spray d Y) := by
  have hc : Continuous (fun p : K.Z × K.G => p.1 * d.jump K p.2) := by fun_prop
  exact measurable_const.mul
    (Y.thick.measurable.comp hc.measurable).stronglyMeasurable.integral_prod_right'.measurable

private theorem spray_nonneg (d : Shot) (Y : Shape K) (z) : 0 ≤ spray d Y z :=
  mul_nonneg d.factor_pos.le <| integral_nonneg (fun _ => Y.thick.nonneg_apply _)

private theorem spray_bdd (d : Shot) (Y : Shape K) : ∃ c, ∀ z, ‖spray d Y z‖ ≤ c := by
  obtain ⟨c,hc⟩ := Y.thick.bdd
  refine ⟨‖d.factor‖ * c, fun z => ?_⟩
  rw [spray, norm_mul]
  gcongr
  simpa using norm_integral_le_of_norm_le (μ := haarProb K.G) (integrable_const c)
    (Eventually.of_forall fun k => hc (z * d.jump K k))

variable (hf : F.Sound)
include hf

private theorem marginal (h : d.On X Y) (u : (F.slot X).Cut A) :
    AddsTo K.κ (fun z => spray d Y z * (dye .high z * F.occ u z))
      (d.area X Y * rk ((F.left d X Y).cut u)) := by
  rw [hf.area_left h, Shot.contact_eq]
  refine ((AddsTo.of_integrable (d.integrable_contact K (F.occ u) Y.thick)).const_mul _).congr
    fun z => ?_
  rw [spray]
  change _ = _ * (TimeGroup.scale z * _)
  ring

private theorem marginalSub (h : d.On X Y) (u v : (F.slot X).Cut A) (t : ℝ) :
    AddsTo K.κ (fun z => spray d Y z *
      (dye .high z * (F.occ u z - if t ≤ 0 then F.occ v z else 0)))
      (d.area X Y * (rk ((F.left d X Y).cut u) -
        if t ≤ 0 then rk ((F.left d X Y).cut v) else 0)) := by
  by_cases ht : t ≤ 0
  · simp only [ht, ↓reduceIte, mul_sub]
    exact (marginal hf h u).sub (marginal hf h v)
  · simpa [ht] using marginal hf h u

theorem mean_left (h : d.On X Y) {x : (F.slot X).Flag A} (hx : F.Centered x) :
    ((F.left d X Y).flag x).mean = 0 := by
  rcases (F.lens d X Y).screen.rank_spec with e | e
  · rw [(F.lens d X Y).screen.trivial_flag ((F.left d X Y).flag x) e]
    simp
  obtain ⟨c,hc⟩ := spray_bdd d Y
  have m := (hf.toSlotLaw.centeredLayer hx .high (spray_measurable d Y)
    (Eventually.of_forall hc)).outer
  obtain ⟨hi,he⟩ := Score.mean_by_layer ((F.left d X Y).flag x).l2.l1
  apply (mul_eq_zero.mp (_ : d.area X Y * _ = 0)).resolve_left ((hf.lens_rank h).mp e).ne'
  rw [he]
  refine AddsTo.unique ?_ m
  refine ((AddsTo.of_integrable hi).const_mul _).congr fun t => ?_
  rw [Beam.ge_flag]
  have mt := marginalSub hf h (x.ge t) ⊤ t
  rw [Beam.cut_top] at mt
  rw [← mt.eq]
  apply integral_congr_ae
  filter_upwards [hf.toSlotLaw.occ_top (X := X) (A := A)] with z hz
  rw [dyeLayer, hz]

variable {f : Port A C} {g : Port B C} {x : (F.slot X).Flag A}

private theorem lens_corr_ind (h : d.On X Y) (ha : f.Apart g)
    (hx : F.Centered x) (v : (F.slot X).Cut B) :
    0 ≤ ((F.left d X Y).flag ((F.slot X).run f x)).pair
      (.ind ((F.left d X Y).cut ((F.slot X).push g v))) := by
  let b := F.left d X Y
  let x' := (F.slot X).run f x
  let v' := (F.slot X).push g v
  change 0 ≤ (b.flag x').pair (.ind (b.cut v'))
  rcases (F.lens d X Y).screen.rank_spec with e | e
  · rw [(F.lens d X Y).screen.trivial_flag (b.flag x') e]
    simp
  rw [← mul_le_mul_iff_right₀ ((hf.lens_rank h).mp e), mul_zero]
  obtain ⟨hi,he⟩ := Score.pair_ind_by_layer (b.flag x').l2.l1 (b.cut v')
  rw [he]
  obtain ⟨c,hc⟩ := spray_bdd d Y
  have m := hf.toSlotLaw.centeredLayer hx .high
    ((spray_measurable d Y).mul (SlotLaw.frac_measurable v)) (c := c * 1) (by
      filter_upwards [hf.toSlotLaw.frac_norm v] with z hz
      rw [Pi.mul_apply, norm_mul]
      exact mul_le_mul (hc z) hz (norm_nonneg _) ((norm_nonneg _).trans (hc z)))
  refine m.outer.mono ((AddsTo.of_integrable hi).const_mul _) fun t => ?_
  rw [Beam.ge_flag]
  have mt : AddsTo K.κ (fun z => spray d Y z * F.dyeTest .high x' v' t z)
      (d.area X Y * (rk (b.cut (x'.ge t ⊓ v')) -
        if t ≤ 0 then rk (b.cut v') else 0)) :=
    marginalSub hf h (x'.ge t ⊓ v') v' t
  refine le_trans ((m.byRow t).mono_ae mt ?_) ?_
  · filter_upwards [hf.toSlotLaw.dyeCorr hf.toHalfLaw ha x v .high t] with z hz
    rw [Pi.mul_apply, mul_assoc]
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp hz.1) (spray_nonneg d Y z)
  · exact mul_le_mul_of_nonneg_left
      (sub_le_sub (rk_mono (le_inf (b.monotone inf_le_right)
        (b.monotone inf_le_left))) le_rfl) (d.area_nonneg X Y)

omit hf in
private theorem pair_nn {R : Screen S} (u v : R.Flag C) (hm : u.mean = 0)
    (hp : ∀ t, 0 ≤ u.pair (.ind (v.ge t))) :
    0 ≤ u.pair v.toScore := by
  rw [(u.l2.pair_by_layer v.l2).2]
  exact integral_nonneg fun t => by simpa [Score.pairLayer, hm] using hp t

theorem slot_pair_nonneg (ha : f.Apart g) (hx : F.Centered x) (y : (F.slot X).Flag B) :
    0 ≤ ((F.slot X).run f x).pair ((F.slot X).run g y).toScore :=
  pair_nn _ _ ((hx.run f).mean hf.toSlotLaw)
    fun t => (hf.toSlotLaw.slot_corr_ind hf.toHalfLaw ha hx (y.ge t)).1

theorem lens_pair_nonneg (h : d.On X Y) (ha : f.Apart g)
    (hx : F.Centered x) (y : (F.slot X).Flag B) :
    0 ≤ ((F.left d X Y).flag ((F.slot X).run f x)).pair
      ((F.left d X Y).flag ((F.slot X).run g y)).toScore :=
  pair_nn _ _ (hf.mean_left h (hx.run f))
    fun t => lens_corr_ind hf h ha hx (y.ge t)

theorem slot_pair_le (ha : f.Apart g) (hx : F.Centered x)
    {y : (F.slot X).Flag B} {M : ℝ} (hm : 0 ≤ M) (hy : y.InRange (-M) M) :
    ((F.slot X).run f x).pair ((F.slot X).run g y).toScore ≤
      2 * M * x.pair (F.signHalf X).toScore := by
  rw [← bandVol_mass hm]
  refine (Score.addsTo_pair hm ((F.slot X).run f x).l2.l1
    ((F.slot X).run_inRange g hy)).mono (.const _ _) fun t => ?_
  simp only [(hx.run f).mean hf.toSlotLaw, zero_div, sub_zero]
  exact (hf.toSlotLaw.slot_corr_ind hf.toHalfLaw ha hx (y.ge t)).2

private theorem right_eq (h : d.On X Y) (v : (F.slot Y).Cut B) :
    d.area X Y * rk ((F.right d X Y).cut v) = d.contact K X.thick (F.occ v) := by
  have a := hf.area_left h.flip v
  rwa [left, hf.lens_flip, Shot.area_flip, Shot.contact_flip] at a

theorem lens_pair_signHalf (h : d.On X Y) (y : (F.slot Y).Flag B) :
    ((F.left d X Y).flag (F.signHalf X)).pair ((F.right d X Y).flag y).toScore = 0 := by
  rw [Score.pair_comm]
  rcases (F.lens d X Y).screen.rank_spec with e | e
  · rw [(F.lens d X Y).screen.trivial_flag ((F.right d X Y).flag y) e]
    simp
  let b := (F.left d X Y).cut (F.half X (A := B))
  have r (v : (F.slot Y).Cut B) :
      rk (b ⊓ (F.right d X Y).cut v) = 1 / 2 * rk ((F.right d X Y).cut v) := by
    apply mul_left_cancel₀ ((hf.lens_rank h).mp e).ne'
    have e' := hf.hit_into h X.half_starts ⊤ v
    rw [hit, hit, Beam.cut_top, top_inf_eq,
      right_eq hf (show d.On X.half Y from ⟨h.valid, h.left.starts X.half_starts, h.right⟩)] at e'
    rw [mul_left_comm _ (1 / 2), right_eq hf h]
    refine e'.trans ?_
    simp [Shape.half, Shot.contact_smul_left]
  have rt := r ⊤
  rw [Beam.cut_top, inf_top_eq] at rt
  rw [signHalf, Beam.flag_addConst, Beam.flag_scale, Beam.flag_ind,
    Score2.toScore_addConst, Score2.toScore_scale, Score2.toScore_ind, pair_binary]
  have hi := ((F.right d X Y).flag y).l2.l1
  rw [sub_eq_zero, (Score.pair_ind_by_layer hi b).2, (Score.mean_by_layer hi).2,
    ← integral_const_mul]
  congr 1
  ext t
  dsimp only
  rw [Beam.ge_flag, r, rt]
  split <;> ring

theorem pair_signHalf_nonneg (hx : F.Centered x) :
    0 ≤ x.pair (F.signHalf X).toScore := by
  have h := hf.toSlotLaw.slot_corr_ind hf.toHalfLaw (Port.apart A A) hx ⊤
  exact h.1.trans h.2

end OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Sound

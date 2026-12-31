module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Shutter.Patch
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Air
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slab

/-! Crossing fee against the wave is the total defect. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf

open Langlands

open _root_.MeasureTheory Langlands.ArithmeticIntersections Langlands.FundamentalCurve Langlands.TimeGroup Langlands.LieQuotient Tiles Angular
open scoped ENNReal


private theorem corr_eq {K : Sky} (f g : Profile K.G) (z : K.Z) :
    corr f.signal g.signal z = Real.exp (z.1.toAdd / 2) * f.crossing g z := by
  rw [Profile.crossing_apply, Profile.interaction, ← integral_const_mul, corr]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [scale]
  rw [add_div, Real.exp_add]
  rw [show Real.exp x.1.toAdd = _ from
    (congrArg Real.exp (add_halves x.1.toAdd)).symm.trans (Real.exp_add _ _)]
  ring

private theorem corr_fee {K : Sky} (f g : Profile K.G) (μ : Measure K.Z)
    (hi : Integrable (corr f.signal g.signal) μ) :
    ENNReal.ofReal (∫ z, corr f.signal g.signal z ∂μ) =
      (f.crossing g).fee (lambda μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hi, Profile.fee, lambda]
  · rw [lintegral_withDensity_eq_lintegral_mul]
    · refine lintegral_congr fun z => ?_
      rw [corr_eq, ENNReal.ofReal_mul (Real.exp_pos _).le]; rfl
    · exact (continuous_fst.toAdd.div_const _).rexp.measurable.ennreal_ofReal
    · exact (Profile.measurable _).ennreal_ofReal
  · exact .of_forall fun z => (corr_eq f g z).symm ▸
      mul_nonneg (Real.exp_pos _).le (Profile.nonneg ..)

variable [WaveTheory.{0}] [HaveLevelWave] [HavePureJump]
  {B : Base} [B.Valid] {T : Tower B} [T.Valid] {c : Backdrop T}

open Shutter

theorem total_fee {X : Shape c.sky} {p q : Shutter c.sky}
    {S : Static} {F : Surface c.sky S} (hf : F.SlotLaw)
    (hd : Disjoint p.set q.set) (hx : X.Regular)
    (hp : (p.shape X).Regular) (hq : (q.shape X).Regular)
    (hw : ((p ⊔ q).shape X).Regular) (A : Alphabet) :
    ENNReal.ofReal (defect (p.cut (⊤ : (F.slot X).Cut A)) (q.cut ⊤)) =
      (crossing X p q).fee (total c) := by
  rw [defect_eq hf hd hx hp hq hw]
  obtain ⟨hi,he⟩ := c.slot_loss (p.patch X) (q.patch X) hp.2 hq.2 (.of_forall fun _ =>
    or_iff_not_imp_left.mpr fun h => by
      by_contra g; exact Set.disjoint_left.mp (patch_disjoint X hd) h g)
  rw [he]; exact corr_fee _ _ _ hi

end OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf

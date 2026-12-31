module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corona.Aperture
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModeTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.CharMoment
import OAI.NumberTheory.Langlands.ArithmeticIntersections.CentralMeasure
import OAI.NumberTheory.Langlands.UDual.Schur
import OAI.NumberTheory.Langlands.UDual.FourierPoly
import OAI.NumberTheory.Langlands.URep.Class.Terms

/-!
# Rotor moment probabilities on the cell group
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


namespace Corona

open MeasureTheory.Langlands

variable (s : Corona L) {f g : Frame L} {T : Finset (Mode L)}


private def throwBlank (p : L.G × L.H) :=
  if p.1 ∈ L.A then L.extend id 1 p.1 else p.2

private lemma throw_meas : Measurable (throwBlank (L := L)) :=
  .ite (measurable_fst (L.A.isOpen.measurableSet))
    ((L.continuous_extend 1 continuous_id).measurable.comp measurable_fst) measurable_snd

private lemma throw_nchar (X : UDual L.H) (x : L.G) :
    (∫ y, nchar X (throwBlank (x,y)) ∂haarProb L.H) =
      (Mode.ofDual X).e x / (Mode.ofDual X).peak := by
  by_cases h : X = 1
  · subst X
    simp [Mode.ofDual, Mode.e, Mode.peak,nchar]
  rw [Mode.ofDual,dite_eq_right h]
  induction x using Lab.byAdmission with
  | yes a =>
      simp only [throwBlank,a.property,ite_true,Lab.extend_coe,id_eq,
        Mode.e,port_coe,Film.coe_poly,Lab.port_coe,UDual.poly_one_apply]
      rw [integral_const]
      have hp := X.dim_pos
      have rp := L.pos
      simp [Mode.peak,nchar]
      field_simp
  | no x hx =>
      have hr : (∫ y, X.char y ∂haarProb L.H) = 0 := by
        simpa [h] using X.char_orthonormal 1
      simp [throwBlank,hx,nchar,integral_div,hr,Mode.e,Lab.port_blank _ hx]

private lemma rotor {a} (ha : |costStar| < a) :
    ∃ μ : Measure L.H, IsProbabilityMeasure μ ∧ IsCentralMeasure μ ∧
      μ.map (·⁻¹) = μ ∧ ∀ X, charMoment μ X = (s.aperture a (.ofDual X) : ℂ) := by
  obtain ⟨ν,hν,e⟩ := s.aperture_law ha
  let v := (ν.prod (haarProb L.H)).map throwBlank
  have : IsProbabilityMeasure v := (Measure.isProbabilityMeasure_map_iff throw_meas.aemeasurable).mpr inferInstance
  have cen := isCentralMeasure_centralize v
  have m X : charMoment (centralize v) X = (s.aperture a (.ofDual X) : ℂ) := by
    rw [charMoment_centralize, ← integral_nchar]
    unfold v
    rw [integral_map throw_meas.aemeasurable (nchar_continuous X).aestronglyMeasurable,
      integral_prod]
    · simp only [throw_nchar]
      rw [integral_div,e,mul_div_cancel_right₀ _
        (Complex.ofReal_ne_zero.mpr (Mode.peak_pos _).ne')]
    · exact Integrable.of_bound
        ((nchar_continuous X).measurable.comp throw_meas).aestronglyMeasurable 1
        (ae_of_all _ fun _ => nchar_bound ..)
  refine ⟨centralize v, inferInstance, cen, cen.map_inv.ext cen ?_, m⟩
  intro X; rw [charMoment_map_inv,m,Complex.conj_ofReal]

lemma resolvent : HasResolvent (fun X => s.rate (.ofDual X)) costStar := by
  refine ⟨fun X => ?_, fun _ h => ?_⟩
  · obtain ⟨a,h⟩ := exists_gt |costStar|
    obtain ⟨μ,hμ,_,_,e⟩ := s.rotor h
    have k := norm_charMoment_le μ X
    rw [e,Complex.norm_real,Real.norm_eq_abs,aperture] at k
    linarith [(div_le_one (s.rate_den h _)).mp (abs_le.mp k).2]
  · simp_rw [mapOrZero_eq_map measurable_inv.aemeasurable]
    exact s.rotor h

lemma delta_eq : delta s.M = fun X => s.rate (.ofDual X) - costStar := by
  funext X
  by_cases h : X = 1
  · simp [delta,Mode.ofDual,h,s.star_cost]
  · simp [delta,Mode.ofDual,h,s.rate_formula]

theorem tensor : TensorEstimates s.M := by
  have nn (X) : 0 ≤ delta s.M X := by rw [s.delta_eq]; exact sub_nonneg.mpr (s.resolvent.le X)
  have gap : MomentGaps (delta s.M) := by rw [s.delta_eq]; exact s.resolvent.momentGaps
  refine ⟨s.star_cost,nn,gap.triangle,gap.real_factor,?_⟩
  intro X Y T hx hy ht h
  have hm : 0 < (X.val * Y.val).mult T := by rw [h,URep.Class.mult_val_self]; decide
  let d := delta s.M
  have b : d T ≤ 2 * (d X + d Y) := by
    have k := pow_le_pow_left₀ (Real.sqrt_nonneg _) (gap.triangle hm).2 2
    linarith [Real.sq_sqrt (nn X),Real.sq_sqrt (nn Y),Real.sq_sqrt (nn T),
      sq_nonneg (√(d X) - √(d Y))]
  simp [d,delta,hx,hy,ht] at b
  linarith

end Corona

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

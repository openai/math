module

public import OAI.NumberTheory.Langlands.FullFiniteContact.FiniteContact
public import OAI.NumberTheory.Langlands.FullArchContact.ArchContact
public import OAI.NumberTheory.Langlands.LocalBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.FieldWaveContact.FieldWave
import OAI.NumberTheory.Langlands.UpperRam.WildMeasure
import OAI.NumberTheory.Langlands.WeilDegree.RegProbability
import OAI.NumberTheory.Langlands.SU2.PoissonTransform
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.LambdaLemmas

/-!
# The contact formulas more explicitly
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open MeasureTheory.Langlands

open _root_.NumberField TimeGroup _root_.MeasureTheory Set
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

namespace FundamentalCurve.FieldWaveContact

theorem formula [Wave K] [FieldWaveContact K]
    (P : ∀ v : Place F, Prolong K ι v)
    (s : Set (ZF K ι)) (hs : MeasurableSet s) :
    lambda (Wave.omegaSub (KF K ι)) s =
      ∑' v, ∫⁻ g, (P v).fieldContact ((fun x => (1,g)*x*(1,g)⁻¹) ⁻¹' s)
            ∂haarProb (KF K ι) := by
  rw [lambda_eq_sum P, Measure.sum_apply _ hs]
  exact tsum_congr fun v => conjAvg_apply _ hs

theorem measurable {v : Place F} (P : Prolong K ι v)
    (s : Set (ZF K ι)) (hs : MeasurableSet s) :
    Measurable (fun g => P.fieldContact ((fun x => (1,g)*x*(1,g)⁻¹) ⁻¹' s)) :=
  measurable_measure_prodMk_left
    (hs.preimage (show Measurable (fun a : KF K ι × ZF K ι => (1,a.1)*a.2*(1,a.1)⁻¹) from by fun_prop))

end FundamentalCurve.FieldWaveContact


variable [FullLocal K] [FullLocalBasic K]

namespace FullFiniteContact
open WeilDegree UpperRam

omit [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] in
theorem slice_time {v : FinPlace F} (P : Prolong K ι v) (w) (u) :
    (P.locFin (w,u)).1.toAdd = deg w * Real.log v.q := by
  rw [P.time_locFin,LocalWeil.ntime_apply_na,P.degree_proj, FinPlace.resCard_comp]
  rfl

theorem eval [FullFiniteContact K] {v : FinPlace F} (P : Prolong K ι v) (m : ℕ)
    (s : Set (ZF K ι)) (hs : MeasurableSet s) (ho : 1 ∉ s) :
    P.fieldContact (s ∩ {z | z.1.toAdd = m * Real.log v.q}) =
      ENNReal.ofReal (Real.log v.q) *
        ((∫⁻ z in P.locFin ⁻¹' s,
          ENNReal.ofReal (SU2.poisson (Real.exp (-(m * Real.log v.q)/2)) z.2)
            ∂((degHaar P.W m).prod (haarProb SU2))) +
         if m = 0 then ∫⁻ r in Ioi (0:ℝ), subHaar (ram r) (P.locW ⁻¹' s) else 0) := by
  have hm := hs.preimage (map_continuous P.locFin).measurable
  rw [← Measure.restrict_apply hs,formula,Measure.smul_apply,smul_eq_mul,
    mapOffOne_apply (map_continuous _).measurable hs ho, kernelSlice,Measure.add_apply,
    regSlice,SU2.poissonMeasure, prod_withDensity_right (by fun_prop), withDensity_apply _ hm,P.q_eq]
  congr 2
  split
  · rw [Measure.map_apply (by fun_prop) hm]
    exact wildMeasure_apply P.W (hs.preimage (map_continuous P.locW).measurable)
  · rfl

theorem ae_pos_poisson (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ u ∂haarProb SU2, 0 < SU2.poisson (Real.exp (-t/2)) u := by
  rcases ht.eq_or_lt with ht | ht
  · subst t
    filter_upwards [Measure.ae_ne (haarProb SU2) (1:SU2)] with u hu
    simpa [SU2.poisson] using SU2.poisson_denom_pos_one hu
  · exact Filter.Eventually.of_forall fun _ =>
      inv_pos.mpr (SU2.poisson_denom_pos
        ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (by linarith)⟩ _)

end FullFiniteContact

namespace FullArchContact

open Langlands

open ArithmeticGeometry.Langlands.ArchKernel Langlands.LocalWeil

def peak (z : TimeGroup Circle) : ℝ :=
  ‖(1 : ℂ) - Real.exp (-z.1.toAdd/2) * z.2‖ ^ 2

def pos : Measure (TimeGroup Circle) :=
  (kappa Circle).withDensity (fun z => ENNReal.ofReal ((peak z)⁻¹))

def neg : Measure (TimeGroup Circle) :=
  (kappa Circle).withDensity
    (fun z => ENNReal.ofReal ((1 + Real.exp (-z.1.toAdd))⁻¹))

theorem measurable_peak : Measurable peak := by unfold peak; fun_prop

theorem ae_peak : ∀ᵐ z ∂kappa Circle, 0 < peak z := by
  let : NullSingletonClass (volume : Measure (Multiplicative ℝ)) :=
    inferInstanceAs (NullSingletonClass (volume : Measure ℝ))
  have h : ∀ᵐ z ∂kappa Circle, z.1.toAdd ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne _ (1:Multiplicative ℝ))
  filter_upwards [h] with z hz
  rw [peak,sq_pos_iff,norm_ne_zero_iff,sub_ne_zero]
  intro e
  have ne := congrArg norm e.symm
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      Circle.norm_coe,mul_one,norm_one,Real.exp_eq_one_iff] at ne
  exact hz (by linarith)

private theorem pos_eq : lambda plus = pos := by
  rw [lambda,plus,pos, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  rw [Pi.mul_apply,← ENNReal.ofReal_mul (plusDensity_nonneg _ _),
      plusDensity,div_mul_eq_mul_div, ← Real.exp_add, neg_div,neg_add_cancel,
      Real.exp_zero,one_div, ← neg_div]
  rfl

private theorem neg_eq : lambda minus = neg := by
  rw [lambda,minus,neg, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  rw [Pi.mul_apply,← ENNReal.ofReal_mul (minusDensity_pos _).le,
      minusDensity,div_mul_eq_mul_div, ← Real.exp_add, neg_div,neg_add_cancel,
      Real.exp_zero,one_div]

private theorem push {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure (TimeGroup Circle)) {f : TimeGroup Circle → TimeGroup G} (hf : Measurable f)
    (ht : ∀ z, (f z).1 = z.1) :
    lambda (μ.map f) = (lambda μ).map f := by
  ext s hs
  rw [Measure.map_apply hf hs,lambda,lambda,withDensity_apply _ hs,
      withDensity_apply _ (hf hs),setLIntegral_map hs (by fun_prop) hf]
  simp_rw [ht]

theorem unweighted [FullArchContact K] {v : InfinitePlace F} (P : Prolong K ι v) :
    P.fieldContact =
      if absDegree v.Comp = 1 then
        (2:ℝ≥0∞)⁻¹ • (pos.map (P.locInf ∘ sheet _) + neg.map (P.locInf ∘ sheetJ _))
      else pos.map (P.locInf ∘ sheet _) := by
  have hm := (map_continuous P.locInf).measurable
  have ep : lambda ((plus.map (sheet _)).map P.locInf) =
      pos.map (P.locInf ∘ sheet _) := by
    rw [Measure.map_map hm (by fun_prop),push _ (by fun_prop)
      (fun z => by simp [P.time_locInf]),pos_eq]
  rw [← lambda_unlambda P.fieldContact,formula,archLaw]
  split
  · rw [Measure.map_smul _ hm.aemeasurable, lambda_smul, Measure.map_add _ _ hm,
      lambda,withDensity_add_measure]
    apply congrArg (fun ν => (2:ℝ≥0∞)⁻¹ • ν)
    refine congrArg₂ _ ep ?_
    change lambda _ = _
    rw [Measure.map_map hm (by fun_prop),push _ (by fun_prop)
        (fun z => by simp [P.time_locInf]),neg_eq]
  · exact ep

end FullArchContact
end OAI.NumberTheory.Langlands

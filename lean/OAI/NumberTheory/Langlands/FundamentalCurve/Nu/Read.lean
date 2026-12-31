module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Nu.Moments
public import OAI.NumberTheory.Langlands.FundamentalCurve.FiniteMoment
public import OAI.NumberTheory.Langlands.FullArchContact.ArchContact
public import OAI.NumberTheory.Langlands.LocalBasic
import OAI.NumberTheory.Langlands.Param.EulerRoots

/-!
# Evaluating the readings
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve
open TimeGroup _root_.NumberField _root_.MeasureTheory Set

namespace Nu

private theorem avg
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [IsTopologicalGroup G]
    [BorelSpace G] [CompactSpace G] [SecondCountableTopology G]
    (μ : Measure (TimeGroup G)) (E : Param (TimeGroup G))
    (φ : ℂ → ℂ) (hp : Measurable φ)
    {s : Set (Multiplicative ℝ)} (hs : MeasurableSet s) :
    ∫ z in {z | z.1 ∈ s}, φ (E.char z⁻¹) ∂(conjAvg μ) =
    ∫ z in {z | z.1 ∈ s}, φ (E.char z⁻¹) ∂μ := by
  let f (z : TimeGroup G) := ({z | z.1 ∈ s} : Set _).indicator (fun z => φ (E.char z⁻¹)) z
  have hm : MeasurableSet {z : TimeGroup G | z.1 ∈ s} := measurable_fst hs
  have hf : Measurable f := Measurable.indicator (by fun_prop) hm
  have hc (z x) : f (z * x * z⁻¹) = f x := by
    classical
    simp [f,indicator,mul_comm z.1,← mul_assoc,E.char_conj]
  rw [← integral_indicator hm, ← integral_indicator hm]
  change ∫ z, f z ∂(conjAvg μ) = ∫ z, f z ∂μ
  have he (ρ : Measure (TimeGroup G)) : ∫ z, f z ∂ρ = ∫ z, z ∂(ρ.map f) := by
    rw [integral_map hf.aemeasurable (by fun_prop)]
  rw [he, he μ]; congr 1
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg hf, lintegral_map hg hf,
    lintegral_conjAvg_class _ (by fun_prop) (by simp [hc])]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] [FullLocal K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  (E : Param (ZF K ι))

section
variable [FiniteMoment K] (v : FinPlace F)

theorem readArtin_eq :
    readArtin (nu K ι) E v = (E.comp (Prolong.std K ι v).locFin).artin := by
  let P := Prolong.std K ι v
  have h :
      ∫ z in {z | z.1 = 1}, E.char z⁻¹ - E.dim ∂conjAvg P.fieldContact =
        -(v.logNorm : ℂ) * (E.comp P.locFin).artin :=
    (avg _ E (· - E.dim) (by fun_prop) (measurableSet_singleton 1)).trans (FiniteMoment.zero ..)
  rw [readArtin,nu,lambda_unlambda,h]
  simp [P, mul_div_cancel_left₀, v.logNorm_pos.ne']

theorem readRoots_eq :
    readRoots (nu K ι) E v = E.fullEuler.roots v := by
  rw [readRoots, Param.fullEuler_roots]
  refine fromPowers_eq (by simp) (fun m => ?_)
  let P := Prolong.std K ι v
  have h :
      ∫ z in {z | z.1.toAdd = primeTimeK (v,m)}, E.char z⁻¹ ∂conjAvg P.fieldContact =
        _ :=
    (avg _ E id measurable_id
      (measurableSet_singleton (Multiplicative.ofAdd (primeTimeK (v,m))))).trans (FiniteMoment.pos ..)
  rw [nu,lambda_unlambda,h,mul_div_cancel_left₀ _ (by exact_mod_cast v.logNorm_pos.ne')]

end

/-- Input: radial value for the archimedean kernel integrated over a box. -/
def ArchMoment : Prop :=
  ∀ (L : Type) [NontriviallyNormedField L] [LocalFld L] [IsArch L]
    (e : Param (LocalWeil L)) (a b : Ioi (0:ℝ)),
    (∫ w in {w | (LocalWeil.ntime L w).toAdd ∈ Ioc a.val b.val},
      e.char w⁻¹ ∂(LocalWeil.archLaw L)) =
    radial e.shifts a b

variable [FullLocalBasic K] [FullArchContact K] (hm : ArchMoment)
include hm

theorem readArch_eq (v : InfinitePlace F) :
    readArch (nu K ι) E v = E.fullEuler.arch v := by
  let P := Prolong.std K ι v
  rw [readArch, Param.fullEuler_arch]
  suffices h : (fun a b : Ioi (0:ℝ) =>
      ∫ z in {z | z.1.toAdd ∈ Ioc a.val b.val}, E.char z⁻¹ ∂nu K ι v)
      = radial (E.comp P.locInf).shifts by
    rw [h, Function.leftInverse_invFun radial_injective]
  funext a b
  have e := nu_eq P.pt ι
  rw [P.place] at e
  rw [e]
  have hs : MeasurableSet {t : Multiplicative ℝ | t.toAdd ∈ Ioc a.val b.val} :=
    (show MeasurableSet (Ioc a.val b.val) from measurableSet_Ioc)
  refine (avg (unlambda P.fieldContact) E id measurable_id hs).trans ?_
  rw [FullArchContact.formula P, setIntegral_map (by exact measurable_fst hs)
    (by fun_prop) (by fun_prop), ← hm]
  simp [P.time_locInf]

theorem readEuler_eq [FiniteMoment K] :
    E.fullEuler = readEuler (nu K ι) E := by
  apply EulerData.ext
  · funext v; exact (readRoots_eq ..).symm
  · funext v; exact (readArch_eq E hm v).symm
  · simp only [readEuler,readArtin_eq,← E.fullEuler_log_conductor,
      Real.exp_log E.fullEuler.conductor_pos]

end Nu

end OAI.NumberTheory.Langlands.FundamentalCurve

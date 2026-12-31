module

import OAI.NumberTheory.Langlands.ArchMeasure
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reg.ArchMass
import OAI.NumberTheory.Langlands.FundamentalCurve.Reg.Arch
import OAI.NumberTheory.Langlands.LambdaLemmas
import OAI.NumberTheory.Langlands.RegBasic

/-! # Regularization dictionary

For use with scalar or coefficient profiles, including §29.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

open Langlands Langlands.FundamentalCurve

open _root_.MeasureTheory Langlands.TimeGroup _root_.NumberField Filter Set _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b c : TimeGroup K → E} {x : PlacePt K}

def normalize (b : TimeGroup K → E) (z : TimeGroup K) : E :=
  Real.exp (z.1.toAdd / 2) • b z

/-- Local absolute prescription, same value used whether or not regular. -/
def bar (x : PlacePt K) (b : TimeGroup K → E) : E := x.reg (normalize b)

/-- Absolute convergence in the subtracted prescription. -/
def Regular (x : PlacePt K) (b : TimeGroup K → E) : Prop :=
  Integrable (regSub x.rational (normalize b)) x.symContact

structure OK (x : PlacePt K) (b : TimeGroup K → E) : Prop where
  regular : Regular x b
  finite {v : FinPlace ℚ} : x.rational = v.toPlace →
    Integrable (fun z => b z - if z.1.toAdd = 0 then b 1 else 0) x.contact ∧
    bar x b = ∫ z, b z - (if z.1.toAdd = 0 then b 1 else 0) ∂x.contact

  infinite {v : InfinitePlace ℚ} : x.rational = v.toPlace →
    (∀ δ : ℝ, 0 < δ → IntegrableOn b {z | δ ≤ |z.1.toAdd|} x.contact) ∧
    Tendsto (fun δ : ℝ =>
      (∫ z in {z | δ ≤ |z.1.toAdd|}, b z ∂x.contact) -
        (2 * ((digammaℝ 1).re + ∫ t in Ioi δ, archDensity 1 t)) • b 1)
      (𝓝[>] 0) (𝓝 (bar x b))

section
omit [GalCompact K] [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [HasContact K]

omit [TopologicalSpace K] in
@[simp] lemma normalize_one : normalize b 1 = b 1 := by simp [normalize]

omit [Group K]

lemma continuous_normalize (h : Continuous b) : Continuous (normalize b) :=
  (by fun_prop : Continuous fun z : TimeGroup K => Real.exp (z.1.toAdd / 2)).smul h

lemma compact_normalize (h : HasCompactSupport b) : HasCompactSupport (normalize b) := h.smul_left

omit [TopologicalSpace K] in
lemma normalize_add : normalize (b+c) = normalize b + normalize c := by
  ext1; simp [normalize,smul_add]

end

theorem Regular.add (h : Regular x b) (k : Regular x c) : Regular x (b+c) := by
  rw [Regular,normalize_add,
    show regSub x.rational (normalize b + normalize c) =
      regSub x.rational (normalize b) + regSub x.rational (normalize c) by
        ext1; simp only [regSub,Pi.add_apply,smul_add]; abel]
  exact Integrable.add h k



theorem Regular.bar_add (h : Regular x b) (k : Regular x c) :
    bar x (b+c) = bar x b + bar x c := by
  rw [bar,normalize_add]; exact x.reg_add h k

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K] [MeasurableSpace K]
  [BorelSpace K] [SecondCountableTopology K] [HasContact K] in
lemma normalize_clm (L : E →L[ℝ] F) :
    normalize (L ∘ b) = L ∘ normalize b := by ext1; simp [normalize]

theorem Regular.clm (h : Regular x b) (L : E →L[ℝ] F) : Regular x (L ∘ b) := by
  rw [Regular,normalize_clm,show regSub x.rational (L ∘ normalize b) =
    L ∘ regSub x.rational (normalize b) by ext1; simp [regSub]]
  exact L.integrable_comp h

theorem Regular.bar_clm [CompleteSpace E] [CompleteSpace F]
    (h : Regular x b) (L : E →L[ℝ] F) : bar x (L ∘ b) = L (bar x b) := by
  rw [bar,normalize_clm]; exact x.reg_comp L h

theorem bar_vanish (x : PlacePt K) (h : b 1 = 0) :
    bar x b = ∫ z, b z ∂x.contact := by
  rw [bar,x.reg_unsub _ (by rwa [normalize_one]), ← x.lambda_symContact]
  exact (integral_lambda _ _).symm


theorem regular_vanish (h : b 1 = 0) :
    Regular x b ↔ Integrable b x.contact := by
  rw [Regular,regSub_eq _ _ (by rwa [normalize_one]), ← x.lambda_symContact]
  exact (integrable_lambda _).symm

/-- Absolute comparison upon subtraction of any profile (in particular a smooth test)
of the same value at the identity. -/
theorem Regular.difference (h : Regular x b) (k : Regular x c)
    (e : b 1 = c 1) :
    Integrable (b - c) x.contact ∧ bar x b = bar x c + ∫ z, (b - c) z ∂x.contact := by
  have hbc : Regular x (b-c) := by
    rw [sub_eq_add_neg]
    exact h.add (k.clm (-ContinuousLinearMap.id ℝ E))
  have z : (b-c) 1 = 0 := sub_eq_zero.mpr e
  exact ⟨(regular_vanish z).mp hbc,
    by rw [← bar_vanish x z, ← k.bar_add hbc]; congr 1; abel⟩

theorem Regular.ok [CompleteSpace E] (m : Reg.ArchMass K)
    (hc : Continuous b) (hs : HasCompactSupport b) (h : Regular x b) :
    OK x b where
  regular := h
  finite {v} hx := by
    let c := fun z => b z - if z.1.toAdd = 0 then b 1 else 0
    have e : normalize c = regSub x.rational (normalize b) := by
      funext z
      simp only [normalize,c,regSub,hx]
      by_cases hz : z.1.toAdd = 0 <;> simp [regCut,hz]

    rw [← x.lambda_symContact, integrable_lambda, integral_lambda]
    change Integrable (normalize c) x.symContact ∧
      bar x b = ∫ z, normalize c z ∂x.symContact
    rw [e]
    refine ⟨h, ?_⟩
    simp [bar,PlacePt.reg,hx,regCoeff]
  infinite {v} hx := by
    let q := fun z : TimeGroup K => |z.1.toAdd|
    have hq : Continuous q := by fun_prop
    have hm := hq.measurable
    constructor
    · intro δ hδ
      let S := {z | δ ≤ q z}
      have hS : IsClosed S := isClosed_le continuous_const hq
      have : FiniteOffOne x.contact := by
        rw [← x.lambda_symContact]; exact x.finite_symContact.lambda
      have : IsFiniteMeasureOnCompacts (x.contact.restrict S) := by
        constructor
        intro T hT
        rw [Measure.restrict_apply hT.measurableSet]
        exact this.lt_top (hT.inter_right hS) (fun h => hδ.not_ge (by simpa [q] using
          (show δ ≤ q 1 from h.2)))
      exact hc.integrable_of_hasCompactSupport (μ := x.contact.restrict S) hs
    · have t := Reg.tendsto_reg m hx h
      rw [normalize_one] at t
      apply t.congr
      intro δ
      congr 1

      have hS : MeasurableSet {z | δ ≤ |(z:TimeGroup K).1.toAdd|} :=
        measurableSet_le measurable_const hm
      rw [← x.lambda_symContact, ← lambda_restrict _ hS, integral_lambda]
      refine setIntegral_congr_set ?_
      have ae : ∀ᵐ z ∂x.symContact, q z ≠ δ := by
        have hz : x.symContact.map q {δ} = 0 := by
          unfold q; rw [m x v hx]; simp
        rw [Measure.map_apply hm (measurableSet_singleton _)] at hz
        simp only [ae_iff, not_not, ne_eq]; exact hz
      filter_upwards [ae] with z hz
      exact propext (lt_iff_le_and_ne.trans (and_iff_left hz.symm))


/-- The local prescription is exactly covariant under reorienting an ordered
edge or further common motion. Even for L¹ results the chosen representatives
here agree **pointwise**, whether or not regular at a particular point. -/
theorem bar_reverse (x : PlacePt K) (b : TimeGroup K → E) :
    bar x (fun z => Real.exp (-z.1.toAdd) • b z⁻¹) = bar x b := by
  rw [bar,bar,← x.reg_inv (normalize b)]
  congr 1
  funext z
  simp only [normalize,smul_smul,← Real.exp_add]
  congr 2
  change z.1.toAdd/2 + -z.1.toAdd = (-z.1.toAdd)/2
  ring

theorem bar_smul (x : PlacePt K) (a : ℝ) (b : TimeGroup K → E) :
    bar x (fun z => a • b z) = a • bar x b := by
  simp only [bar,PlacePt.reg, regSub,normalize,smul_add, ← integral_smul,smul_sub]
  simp only [smul_comm a]

theorem bar_both (x : PlacePt K) (r : TimeGroup K) (b : TimeGroup K → E) :
    bar x (fun z => Real.exp r.1.toAdd • b (r*z*r⁻¹)) =
    Real.exp r.1.toAdd • bar (r • x) b := by
  rw [bar_smul,bar,bar,x.reg_smul_pt]
  congr 2
  funext z
  simp [normalize]


section
variable {ι : Type*}

lemma regular_zero (x : PlacePt K) : Regular x (0 : TimeGroup K → E) :=
  (regular_vanish rfl).mpr (integrable_zero _ _ _)

lemma regular_sum (s : Finset ι) (b : ι → TimeGroup K → E)
    (h : ∀ i ∈ s, Regular x (b i)) :
    Regular x (∑ i ∈ s, b i) :=
  Finset.sum_induction _ _ (fun _ _ => Regular.add) (regular_zero _) h

end

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

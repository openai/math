module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Bracket.DiagonalBound
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Basic
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Defect

/-!
# Nuclear diagonal bound via Schur averaging
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
open _root_.MeasureTheory TimeGroup Schatten FundamentalCurve
open scoped NNReal ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]
  [Wave K]

open _root_.OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Bracket

def loss (ρ : UDual K) (t : ℝ) (z : TimeGroup K) :=
  (1 - (char ρ t z).re).toNNReal

omit [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K] in
lemma weight_eq (e : Energy.Estimates K) (ρ : UDual K) (t)
    (h : Energy.Good (char ρ t)) :
    (weight ρ t : ℝ≥0∞) = 1 + ∫⁻ z, (loss ρ t z : ℝ≥0∞) ∂nearOmega K := by
  have pos (z) : 0 ≤ (1 - char ρ t z).re := by
    rw [Complex.sub_re, Complex.one_re]
    exact sub_nonneg.mpr ((Complex.re_le_norm _).trans (h.norm_le _))
  rw [weight, ← ENNReal.ofReal_coe_nnreal, e.real _ h,
    ENNReal.ofReal_add zero_le_one (integral_nonneg pos), ENNReal.ofReal_one,
    ofReal_integral_eq_lintegral_ofReal (f := fun x => (1 - char ρ t x).re) (e.int _ h).re
      (Filter.Eventually.of_forall pos)]
  simp only [Complex.sub_re, Complex.one_re]
  rfl

def gap (ρ : UDual K) (t) (z) := xi ρ t z - xi ρ t 1

def DefectBound (C : ℝ≥0) : Prop :=
  ∀ ρ : UDual K, ∀ t, (∫⁻ z, eTraceNorm (gap ρ t z) ∂nearOmega K) ≤
    ρ.dim * (C * (weight ρ t : ℝ≥0∞))

def rotate (k : K) (z : TimeGroup K) : TimeGroup K :=
  (1,k) * z * ((1,k) : TimeGroup K)⁻¹

namespace Bracket

open MeasureTheory.Langlands

variable (R : Bracket K)

/-- Schur estimate with no denominator, applied to mode defect. -/
def Schur : Prop :=
  ∀ ρ t H z, (ρ.dim : ℝ≥0∞) *
    (∫⁻ k, ‖R.B ρ H (gap ρ t (rotate k z))‖ₑ ∂haarProb K) ≤
    eTraceNorm (gap ρ t z) * eTraceNorm H

omit [CompactSpace K] in
private lemma rotate_preserving (w : Wave.Basic (Wave.L K) (Wave.omega K)) (k : K) :
    MeasurePreserving (rotate k) (nearOmega K) (nearOmega K) := by
  have c : Continuous (rotate k) := by unfold rotate; fun_prop
  have e : rotate k ⁻¹' Energy.near K = Energy.near K := by
    ext z; simp [rotate, Energy.near, Energy.x]
  have m : MeasurableSet (Energy.near K) := by unfold Energy.near Energy.x; measurability
  exact ⟨c.measurable, by
    unfold nearOmega
    conv_lhs => rw [← e]
    rw [← Measure.restrict_map c.measurable m]
    rw [show (Wave.omega K).map (rotate k) = Wave.omega K from w.map_conj_eq _]⟩

lemma mean [SecondCountableTopology K] [SFinite (Wave.omega K)]
    (w : Wave.Basic (Wave.L K) (Wave.omega K)) (s : R.Schur)
    {C} (d : DefectBound (K := K) C) : R.MeanBound C := by
  intro ρ t H
  let f z := ‖R.B ρ H (gap ρ t z)‖ₑ
  have g : Continuous (gap ρ t) := (continuous_xi _ _).sub continuous_const
  have fc : Continuous f := ((R.B ρ H).continuous.comp g).enorm
  have gm : Measurable fun z => eTraceNorm (gap ρ t z) :=
    (lowerSemicontinuous_eTraceNorm
      (fun _ _ => continuous_const.inner (g.clm_apply continuous_const))).measurable
  have sw : (∫⁻ z, f z ∂nearOmega K) =
      ∫⁻ z, ∫⁻ k, f (rotate k z) ∂haarProb K ∂nearOmega K := by
    rw [lintegral_lintegral_swap]
    · simp_rw [fun k => (rotate_preserving w k).lintegral_comp fc.measurable]
      simp
    · exact (fc.comp (show Continuous (fun p : TimeGroup K × K => rotate p.2 p.1)
        from by unfold rotate; fun_prop)).aemeasurable
  change (∫⁻ z, f z ∂nearOmega K) ≤ _
  apply (ENNReal.mul_le_mul_iff_right (a := ↑ρ.dim)
    (by exact_mod_cast (dim_pos ρ).ne') (by simp)).mp
  rw [sw, ← lintegral_const_mul' _ _ (by simp)]
  refine (lintegral_mono (s ρ t H)).trans ?_
  rw [lintegral_mul_const _ gm, ← mul_assoc, ← mul_assoc]
  simpa only [mul_assoc] using mul_le_mul_left (d ρ t) (eTraceNorm H)

end Bracket

/-- The TC-valued mode defect witnesses Defect. -/
def Tame (ρ : UDual K) (t : ℝ) : Prop :=
  ∃ f : TimeGroup K → TC ℂ ρ.Space ρ.Space,
    (∀ z, eTraceNorm (gap ρ t z) = ‖f z‖ₑ) ∧
    Defect (ρ.dim * 2) f (fun z => ρ.dim * loss ρ t z)

omit [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K] in
lemma defectBound (e : Energy.Estimates K)
    (h : ∀ ρ : UDual K, ∀ t, Energy.Good (char ρ t))
    (g : ∀ ρ : UDual K, ∀ t, Tame ρ t)
    {C : ℝ≥0} (a : Absorbs (nearOmega K) C) :
    DefectBound (K := K) (5 + C * 2) := by
  intro ρ t
  obtain ⟨f,hf,hg⟩ := g ρ t
  simp_rw [hf]
  refine (a hg).trans ?_
  rw [weight_eq e _ _ (h ρ t)]
  simp only [ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_add, ENNReal.coe_ofNat]
  rw [lintegral_const_mul' _ _ (by simp), add_mul, mul_add (ρ.dim : ℝ≥0∞)]
  apply add_le_add
  · rw [mul_left_comm]
    exact mul_le_mul_right (mul_le_mul_right le_add_self _) _
  · rw [mul_left_comm]
    exact mul_le_mul_right (le_mul_of_one_le_right' le_self_add) _

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc

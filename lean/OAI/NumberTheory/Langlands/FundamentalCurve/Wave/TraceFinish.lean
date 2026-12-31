module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Consequences
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.TraceDist
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.TraceBound
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.PoleTrace
import OAI.NumberTheory.Langlands.URep.CylChar
import OAI.NumberTheory.Langlands.CylExtend
import OAI.NumberTheory.Langlands.SubMeasure
import OAI.NumberTheory.Langlands.UDual.Schur
import OAI.NumberTheory.Langlands.Comp
import OAI.NumberTheory.Langlands.Schatten.Trace

/-!
# P2 Theorem fc:flow:alltests

Completion from central-distribution extensionality and atom integral formula.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open Analysis.Langlands

open TimeGroup _root_.MeasureTheory Schatten
open scoped ContDiff ComplexConjugate

/-- Auxiliary inputs. -/
public class TraceInput : Prop where
  ext {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    {L M : (TimeGroup G → ℂ) → ℂ} :
    IsCentralDistribution L → IsCentralDistribution M →
    (∀ (ρ : UDual G) {h : ℝ → ℂ}, ContDiff ℝ ∞ h → HasCompactSupport h →
      L (fun z ↦ h z.1.toAdd * ρ.char z.2) = M (fun z ↦ h z.1.toAdd * ρ.char z.2)) →
    EqOnTest L M
  atoms {Z : Measure ℝ} : FrequencyBound Z →
    ∀ {h : ℝ → ℂ}, ContDiff ℝ ∞ h → HasCompactSupport h →
      (∫ t, angFT h t ∂Z) = ∑' t, (Z.real {t} : ℂ) * angFT h t

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

open scoped Classical in
private lemma pair_char (ρ : UDual K) (h : ℝ → ℂ) (p : TimeMode K) :
    (∫ z : TimeGroup K, h z.1.toAdd * ρ.char z.2 * p.char z⁻¹ ∂kappa K) =
      if ρ = p.1 then angFT h p.2 else 0 := by
  have he (z : TimeGroup K) : h z.1.toAdd * ρ.char z.2 * p.char z⁻¹ =
      (timeChar p.2 z.1 * h z.1.toAdd) * (ρ.char z.2 * conj (p.1.char z.2)) := by
    rw [TimeMode.char_apply, Prod.fst_inv, Prod.snd_inv, timeChar_inv, neg_neg,
      show p.1.char z.2⁻¹ = _ from p.1.urep.char_inv z.2]
    ring
  simp_rw [he]
  rw [kappa, integral_prod_mul (fun x ↦ timeChar p.2 x * h x.toAdd)
    (fun k ↦ ρ.char k * conj (p.1.char k)), ρ.char_orthonormal]
  split
  · rw [mul_one]; rfl
  · rw [mul_zero]

variable (V : HilbRep (TimeGroup K))

private lemma average_sub [T2Space K] (H : OpenSubgroup K) {f : TimeGroup H → ℂ} (hf : CylTest f) :
    V.subAverage H f = (H.index : ℂ) • V.timeAverage (extend H f) := by
  ext v
  have he := hf.extend
  rw [smul_apply, V.subAverage_apply H hf.continuous hf.hasCompactSupport,
    V.timeAverage_apply he.continuous he.hasCompactSupport, ← subMeasure_kappa,
    integral_subMeasure, Nat.cast_smul_eq_nsmul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  by_cases h : z.2 ∈ H
  · obtain ⟨_,rfl⟩ := (mem_range_incl H z).mpr h
    simp
  · simp [extend_eq_zero _ _ h]

variable [Wave K] [Laws K] [Realizes V] [TraceInput]

set_option backward.isDefEq.respectTransparency.types false in
private lemma rhs_char (ρ : UDual K) {h : ℝ → ℂ} (hd : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) :
    traceRHS V (fun z ↦ h z.1.toAdd * ρ.char z.2) = L K (fun z ↦ h z.1.toAdd * ρ.char z.2) := by
  classical
  rw [Laws.spectral.formula _ hd hc, traceRHS, poleIntegral_char _ hd.continuous hc]
  congr 1
  let f := fun z : TimeGroup K ↦ h z.1.toAdd * ρ.char z.2
  have hf : CylTest f :=
    (cylTest_of_time hd hc).mul_right ρ.urep.cylSmooth_char_snd
  let a := trace (V.timeAverage f)
  let m := (decomp V).mult
  let term (p : TimeMode K) := if ρ = p.1 then angFT h p.2 else 0
  let w (p : TimeMode K) := m p * term p
  have h₁ : HasSum (fun i : (p : TimeMode K) × Fin (m p) ↦ term i.1) a :=
    (hasSum_time_trace V hf).congr_fun (fun i ↦ (pair_char ρ h i.1).symm)
  have h₂ : HasSum w a := by
    refine h₁.sigma (g := w) fun p ↦ ?_
    simpa [w] using hasSum_fintype (fun _ : Fin (m p) ↦ term p)
  let i (t : ℝ) : TimeMode K := ⟨ρ,t⟩
  have hi : Function.Injective i := fun _ _ h ↦ congrArg (fun p : TimeMode K ↦ p.2) h
  have hz : ∀ p ∉ Set.range i, w p = 0 := by
    intro p hp
    have : ρ ≠ p.1 := fun he ↦ hp ⟨p.2, TimeMode.ext he rfl⟩
    simp [w, term, this]
  rw [TraceInput.atoms (Laws.spectral.bound ρ) hd hc]
  refine HasSum.tsum_eq ?_ |>.symm
  change HasSum _ a
  refine ((hi.hasSum_iff hz).mpr h₂).congr_fun fun t ↦ ?_
  have : freq ρ {t} = m (i t) := freq_eq_mult V (i t)
  simp [w, term, measureReal_def, this, i]

private lemma identity {f : TimeGroup K → ℂ} (hf : CylTest f) :
    L K f = traceRHS V f := by
  obtain ⟨q,g,hg,rfl⟩ := hf.eventually.exists
  refine TraceInput.ext (Laws.distribution q) (traceRHS_dist V q) ?_ hg
  intro ρ h hd hc
  have he := rhs_char V (ρ.comp q.proj q.proj_surjective) hd hc
  simp only [UDual.char_comp] at he
  exact he.symm

private lemma all_tests [T2Space K] : AllTests V where
  traceClass := time_traceClass V
  identity := identity V
  traceClass_sub H f hf := by
    rw [average_sub V H hf]
    exact (time_traceClass V hf.extend).smul _
  identity_sub H f hf := by
    rw [average_sub V H hf, (time_traceClass V hf.extend).trace_smul, poleIntegral_sub,
      Lsub, identity V hf.extend, traceRHS, mul_sub, smul_eq_mul]

public theorem traceAPI_of_input : TraceAPI where
  allTests V := all_tests V

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave

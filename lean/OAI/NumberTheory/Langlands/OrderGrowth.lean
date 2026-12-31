module

public import OAI.NumberTheory.Langlands.MerUnits.GammaMer
public import OAI.NumberTheory.Langlands.LocalEulerFactors
public import OAI.NumberTheory.Langlands.EulerData.VerticalAPI
public import OAI.NumberTheory.Langlands.MerUnits.OrderAlgebra
public import OAI.NumberTheory.Langlands.HadamardAPI
import OAI.NumberTheory.Langlands.MerUnits.VerticalPL
import OAI.NumberTheory.Langlands.LFunctionContinuation

/-!
# Growth of L-functions in vertical strips

Conditional only on our Hadamard interface. Covers P3 (ana:vertical)
by Phragmén–Lindelöf as there.
-/

public section

namespace OAI.NumberTheory.Langlands

open Set Filter
open scoped Real ComplexConjugate

namespace MerUnits

lemma verticalRate_ofShifts (A : Multiset ℂ) :
    (ofShifts A).VerticalRate (- (π / 4) * A.card) := by
  induction A using Multiset.induction_on with
  | empty => simpa using verticalRate_one
  | cons μ A ih =>
    rw [ofShifts_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm]
    exact (verticalRate_Gammaℝ.translate μ).mul ih

lemma entireOrderOne_inv_ofShifts (A : Multiset ℂ) : (ofShifts A)⁻¹.EntireOrderOne := by
  induction A using Multiset.induction_on with
  | empty => simpa using entireOrderOne_one
  | cons μ A ih =>
    rw [ofShifts_cons, mul_inv, ← map_inv]
    exact (entireOrderOne_inv_Gammaℝ.translate μ).mul ih

lemma verticalRate_expLinear (x : ℝ) : (expLinear x).VerticalRate 0 := by
  intro a b
  obtain ⟨C, h⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (f := fun t ↦ x * t) (by fun_prop)
  have hC : 0 < max 1 C := by positivity
  refine ⟨_, hC, ?_⟩
  filter_upwards [verticalEnd_mem _, verticalEnd_ge _ (Real.exp 1)] with z hz hi
  refine ⟨expLinear_ne_zero _ _, ?_⟩
  simp only [expLinear_apply, Complex.norm_exp, Real.log_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  refine ((h z.re hz).trans (le_max_right 1 C)).trans ?_
  exact le_mul_of_one_le_right hC.le
    (by simpa using Real.log_le_log (Real.exp_pos _) hi)

lemma VerticalRate.conjugate {f : MerUnits} {c : ℝ} (h : f.VerticalRate c) :
    f.conjugate.VerticalRate c := by
  intro a b
  obtain ⟨C, hc, hC⟩ := h a b
  obtain ⟨T, hT⟩ := eventually_verticalEnd.mp hC
  refine ⟨C, hc, eventually_verticalEnd.mpr ⟨T, fun z hz hi ↦ ?_⟩⟩
  simpa using hT (conj z) (by simpa) (by simpa)

end MerUnits

namespace EulerData

open MerUnits

variable {K : Type} [Field K] [NumberField K] (D : EulerData K)

lemma verticalRate_conductorFactor : D.conductorFactor.VerticalRate 0 := by
  simpa [conductorFactor] using verticalRate_expLinear (Real.log D.conductor / 2)

lemma verticalRate_archFactor :
    D.archFactor.VerticalRate (- (π / 4) * D.shifts.card) :=
  verticalRate_ofShifts _

lemma entireOrderOne_inv_archFactor : D.archFactor⁻¹.EntireOrderOne :=
  entireOrderOne_inv_ofShifts _

lemma quotOrderOne_archFactor : D.archFactor.QuotOrderOne := by
  simpa using D.entireOrderOne_inv_archFactor.quotOrderOne.inv

lemma entireOrderOne_conductorFactor : D.conductorFactor.EntireOrderOne :=
  entireOrderOne_expLinear _

lemma quotOrderOne_completed_iff : D.completed.QuotOrderOne ↔ D.L.QuotOrderOne := by
  unfold completed
  have h := D.entireOrderOne_conductorFactor.quotOrderOne.mul D.quotOrderOne_archFactor
  refine ⟨fun hc ↦ ?_, h.mul⟩
  simpa only [inv_mul_cancel_left] using h.inv.mul hc

lemma quotOrderOne_completedCentered_iff :
    D.completedCentered.QuotOrderOne ↔ D.completed.QuotOrderOne := by
  rw [completedCentered_eq]
  refine ⟨fun hc ↦ ?_, (quotOrderOne_const _).mul⟩
  simpa only [inv_mul_cancel_left] using
    (quotOrderOne_const (D.conductorUnit (-(1/2)))).inv.mul hc

variable {D}

private lemma boundary (hc : D.HasContinuation) {a b : ℝ} (ha : D.HasGrowth a) (hb : a + 1 < b)
    {ε : ℂˣ} (he : D.HasFE ε) :
    (D.L:Mer).IsVerticalPolyOn {b} ∧ (D.L:Mer).IsVerticalPolyOn {1-b} := by
  obtain ⟨C, hC⟩ := hc.exists_bound_L ha hb
  constructor
  · exact .of_bounded ((verticalEnd_mem _).mono (fun z hz ↦ (hC z (mem_singleton_iff.mp hz).ge).1))
  let f := D.conductorFactor * D.archFactor
  have eq : D.L = const ε * ((f.reflect 1).conjugate / f) * (D.L.reflect 1).conjugate := by
    have h := he.eq_mer
    unfold completed at h
    change f * _ = const ε * ((f * D.L).reflect 1).conjugate at h
    rw [map_mul, map_mul] at h
    calc
      _ = f * D.L / f := by simp
      _ = _ := by rw [h, div_eq_mul_inv, div_eq_mul_inv]; ac_rfl
  have hv := D.verticalRate_conductorFactor.mul D.verticalRate_archFactor
  have hp := ((hv.reflect 1).conjugate.div hv).poly (by simp)
  rw [eq, map_mul, map_mul]
  refine ((show (val (const ε)).IsVerticalPolyOn {1-b} from ?_).mul
    (by simpa only [Icc_self] using hp (1-b) (1-b))).mul (.of_bounded (C := C) ?_)
  · simpa using Mer.isVerticalPoly_const ε (1-b) (1-b)
  · filter_upwards [verticalEnd_mem _] with z hz
    have hz' : z.re = 1-b := hz
    simpa using (hC (1-conj z) (by simp [hz'])).1

theorem verticalTheorem_of_hadamard [Hadamard] : VerticalTheorem := by
  intro K _ _ D ε hc he ho hf a b
  obtain ⟨σ, hσ⟩ := hc.exists_growth
  obtain ⟨t, ht⟩ := exists_gt (max (max 1 (1-a)) (max (σ+1) b))
  rw [max_lt_iff, max_lt_iff, max_lt_iff] at ht
  obtain ⟨hr, hl⟩ := boundary hc hσ ht.2.1 he
  have hf' : {s | D.L.ord s < 0}.Finite :=
    hf.subset (fun s hs ↦ (D.ord_completed_le s).trans_lt hs)
  have hi := (D.quotOrderOne_completed_iff.mp ho).interpolate hf' (by linarith) hl hr
  exact hi.mono (Icc_subset_Icc (by linarith) ht.2.2.le)

end EulerData

end OAI.NumberTheory.Langlands

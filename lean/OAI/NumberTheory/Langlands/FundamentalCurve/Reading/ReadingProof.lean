module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Reading
public import OAI.NumberTheory.Langlands.FundamentalCurve.CharacterLaw.Character
public import OAI.NumberTheory.Langlands.FlowLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.MassLaws
public import OAI.NumberTheory.Langlands.LocalBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.ReadingLocal
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.ReadingLimits
import OAI.NumberTheory.Langlands.TimeMultLemmas

/-!
# Atom readout and Satake decoding
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reading

open Analysis.Langlands

open Complex _root_.Filter _root_.Topology Wave

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  [MeasurableSpace K] [Wave K]
  (H : Harmonic K) [FlowLaws H] [MassLaws H]
  (A : HilbRep (ZF K ι)) [FiniteDimensional ℂ A] (hu : A.Unitary)

private def pulseTrace (d : Fin 3) (a r : ℝ) : ℂ :=
  Schatten.trace ((H.flow d (KF K ι) A).integrate (pulse a r))

include hu

omit [MassLaws H] in
private lemma pulseTrace_one (a r : ℝ) (hr : 0 < r) :
    negative (freq H A) a r = - pulseTrace H A 1 a r := by
  have e := ((FlowLaws.law (H := H) 1 (KF K ι) A hu).trace (smooth a hr) (compact a hr)).tsum_eq
  have eq : (H.flow 1 (KF K ι) A).lineDim (Harmonic.weight 1) = freq H A := by
    funext t
    unfold freq HilbRep.lineDim HilbRep.lineSpace
    rw [show (Harmonic.weight 1 : ℂ) = 1/2 by simp [Harmonic.weight]]
  rw [eq] at e
  simpa [Harmonic.weight, negative, pulseTrace, angFT] using e

private lemma pulseTrace_even (a : ℝ) (d : Fin 3) (hd : d ≠ 1) :
    Tendsto (pulseTrace H A d a) (𝓝[>] 0) (𝓝 0) := by
  let m := (H.flow d (KF K ι) A).lineDim (Harmonic.weight d)
  have hm : (Function.support m).Finite := by
    rw [show m = _ from funext (H.lineDim_even d (KF K ι) A hu hd)]
    exact URep.Class.finite_timeMult_support _
  let s (t : ℝ) : ℂ := Harmonic.weight d - 1/2 + I * t
  have e := tendsto_finsetSum hm.toFinset (fun t _ =>
    (tendsto_laplace (a := a) (s t)).const_mul (m t : ℂ))
  simp only [mul_zero, Finset.sum_const_zero] at e
  apply e.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [pulseTrace, ← ((FlowLaws.law (H := H) d (KF K ι) A hu).trace
    (smooth a hr) (compact a hr)).tsum_eq, tsum_eq_sum (s := hm.toFinset)]
  intro t ht
  rw [hm.mem_toFinset, Function.notMem_support] at ht
  unfold m at ht
  rw [ht, Nat.cast_zero, zero_mul]

variable [Stabilizers K] [FullLocal K] [CharacterLaw K]

private lemma pulseTrace_error (a : ℝ) :
    Tendsto (fun r => (A.parameter hu).euler.trace (pulse a r) - negative (freq H A) a r)
      (𝓝[>] 0) (𝓝 0) := by
  have e := (pulseTrace_even H A hu a 0 (by decide)).add
    (pulseTrace_even H A hu a 2 (by decide))
  rw [add_zero] at e
  apply e.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hs := smooth a hr
  have hc := compact a hr
  have eq : H.supertrace (KF K ι) A (pulse a r) = (A.parameter hu).euler.trace (pulse a r) := by
    rw [FlowLaws.supertrace _ A hu hs hc, ← CharacterLaw.formula _ _ hs hc]
    simp_rw [HilbRep.parameter_char_dual]
  rw [pulseTrace_one H A hu a r hr, ← eq, Harmonic.supertrace]
  unfold pulseTrace
  abel

variable [FullLocalBasic K]

lemma readout (v : FinPlace F) (hg : goodAt K ι v {k | A.ρ (1,k) = 1})
    {z} (hz : z ∈ frobs K ι v) :
    Readout v (freq H A) (freq H (twist A v)) (A.ρ z⁻¹).toLinearMap.charpoly.roots := by
  rw [← satake A hu v hg hz]
  refine ⟨nonzero A hu v, fun k => ?_⟩
  have h := tendsto_trace_sub _ _ v k (roots_at A hu v hg) (roots_other A hu v)
  have e := h.sub ((pulseTrace_error H A hu (primeTimeK (v,k))).sub
    (pulseTrace_error H _ (unitary_twist A v hu) (primeTimeK (v,k))))
  rw [sub_zero, sub_zero] at e
  apply e.congr
  intro r
  abel

omit hu

theorem law : Law H where
  reads A _ v hu hg _ hz := (readout H A hu v hg hz).decode_eq

end OAI.NumberTheory.Langlands.FundamentalCurve.Reading

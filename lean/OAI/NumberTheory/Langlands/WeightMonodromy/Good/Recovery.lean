module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Pole.PoleAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Height.HeightAPI
public import OAI.NumberTheory.Langlands.FRep.Sparse
public import OAI.NumberTheory.Langlands.TraceAPI
public import OAI.NumberTheory.Langlands.AwayWeightsPurity
public import OAI.NumberTheory.Langlands.WeightMonodromy.MaskDefs
import OAI.NumberTheory.Langlands.RootBound
import OAI.NumberTheory.Langlands.TranslatesBasic
import OAI.NumberTheory.Langlands.FRep.TraceRestriction
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.FRep.TraceBasic
import OAI.NumberTheory.Langlands.SameJordan
import OAI.NumberTheory.Langlands.FRep.Order
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.SparseBasic
import OAI.NumberTheory.Langlands.PlacesRational
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# From first-trace controls to arithmetic recovery

The core of Z:mask. From polylog height and denominator control on a sample,
upgrade via pole and height, then use recognition on sparse samples. This core
serves both Z:mask and geometric purity.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Good

open _root_.Filter

variable {p : ℕ} [Fact p.Prime] (X : FRep (QpBar p) (AbsGal ℚ))
variable (ι : AlgClosure ℚ →+* QpBar p)

/-- First traces in one number field, of polylog height, with
fixed denominator off a thin set. -/
structure Control : Prop where
  height : ∃ (E : IntermediateField ℚ (AlgClosure ℚ)), FiniteDimensional ℚ E ∧
    ∃ C : ℝ, ∀ᶠ v in cofinite,
      (∃ x ∈ E, X.aFrobTrace v = ι x) ∧
      weilHeight (X.aFrobTrace v) ≤ Real.log v.q ^ C
  denom : ∃ (m : ℕ), 0 < m ∧ ∃ S u, SampleSet S u ∧
    ∀ v ∈ S, IsIntegral ℤ (m * X.aFrobTrace v)

variable {X ι}

theorem recover (pole : LT.Pole) (height : LT.Height) (hx : X.TraceOK)
    (hf : FrobeniusFunction X.char) (h : Control X ι) :
    ∃ E β, X.SparseArithmeticBound ι E β := by
  have hp : LT.PolyHeight X.char := ⟨ι,h.height⟩
  obtain ⟨m,hm,S,u,hS,hden⟩ := h.denom
  have hr := pole X hx.isContinuous hx.finitelyRamified hx.semisimple hp S u hS (fun _ => m)
    (fun v hv => ⟨hm,hden v hv⟩) (isLittleO_log_const m)
  have hi : ∀ᶠ v in cofinite, IsIntegral ℤ (X.aFrobTrace v) :=
    hx.finitelyRamified.mono fun v hv => FRep.integral_aFrobTrace_of_roots (hr v hv)
  obtain ⟨β,hβ,T,hT,hT'⟩ := height X.char hf hp hi
  have hs : SampleSet T (fun j => j) := by
    refine ⟨fun v _ => v.q_rat, tendsto_natCast_atTop_atTop, fun R hR => ?_⟩
    refine Tendsto.comp (g := fun t => missingMass T t R) ?_ tendsto_natCast_atTop_atTop
    exact squeeze_zero' (.of_forall fun _ => missingMass_nonneg ..) (hT' R hR 1)
      (tendsto_rpow_neg_atTop zero_lt_one)
  obtain ⟨E,hE,C,hC⟩ := h.height
  refine ⟨E,β,.of_eventually hE hβ hs Nat.mono_cast natCast_sample_gap (fun _ => 1)
    (isLittleO_log_const 1) zero_le_one ?_⟩
  rw [eventually_inf_principal]
  filter_upwards [hC,hi] with v hc hi hv
  obtain ⟨x,hx',e⟩ := hc.1
  rw [Nat.cast_one,one_mul]
  refine ⟨Nat.zero_lt_one,x,hx',e,?_,?_⟩
  · rw [one_mul]
    exact (isIntegral_algHom_iff ι.toIntAlgHom ι.injective).mp (e ▸ hi)
  · rw [←allNormLe_map_iff ι,←e]
    exact (hT v hv).1

/-- Recover integral Frobenius polynomials, a common field, and weights.
Apply recognition to the new sample bound. Then use the uniform field,
and take weights on restriction. -/
theorem recoverConstituents [TraceTheorem] [WeightTheorem]
    (pole : LT.Pole) (height : LT.Height) (hx : X.TraceOK)
    (h : Control X ι) : Mask.Conclusion X ι := by
  obtain ⟨E,b,s⟩ := recover pole height hx (.of_char hx.1 hx.2) h
  have r := RecognitionTheorem.sparse hx s
  obtain ⟨D,-,hD,u⟩ := TraceTheorem.uniform hx r
  have unif : X.UniformJordanField ι D := u hx (r.traceField hx.2).sameTrace
  refine ⟨D,hD,fun f => ?_⟩
  have ok := hx.galRes f
  have recg := RecognitionTheorem.galRes hx r f
  have wt := WeightTheorem.weighted ok (recg.arithmeticBound ok.2)
  refine ⟨_,ok.eventually_bigGood,fun W hs hi => ?_⟩
  obtain ⟨w,-,hw⟩ := wt.simple hs hi
  refine ⟨w,fun v hv => ⟨(unif f (.sub .self (hi.embeds ok.3)) v hv).roots,
    fun x hx => ⟨recg.integral v hv x (Multiset.mem_of_le (hi.roots_le v.aFrob) hx),?_⟩⟩⟩
  simpa only [Int.cast_natCast] using hw v hv x hx

end OAI.NumberTheory.Langlands.WeightMonodromy.Good

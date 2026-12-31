module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Conclusion
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveContact.Wave
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Laws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Realizes
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.AllTests
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Tails
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reg.Absolute
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reg.ArchMass
public import OAI.NumberTheory.Langlands.LocalBasic
public import OAI.NumberTheory.Langlands.FullFiniteContact.FiniteContact
public import OAI.NumberTheory.Langlands.FullArchContact.ArchContact
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Weak
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Copies
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Witness
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.ContactAbs
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Unpack
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Energy.Done
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Sampling.Done
import OAI.NumberTheory.Langlands.SchattenFinite
import OAI.NumberTheory.Langlands.Schatten.Block
import OAI.NumberTheory.Langlands.Cyl
import OAI.NumberTheory.Langlands.FiniteOffOne

/-!
# Trace class via weighted Fourier integrability; nuclear diagonal formula
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
open _root_.MeasureTheory TimeGroup Schatten FundamentalCurve
open scoped NNReal ENNReal


section criterion
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]
  [Wave K]
  (V : HilbRep (TimeGroup K)) [Wave.Realizes V]
  [Wave.Laws K]

private lemma sample_eq_tc {f : TimeGroup K → ℂ} (hf : Test f) :
    sampleGauge K f = tc V V.timeAverage f := by
  let d := Wave.decomp V
  have b : Blocks d.emb d.emb (V.timeAverage f) (fun i => copy f i.1) :=
    ⟨d.sum, d.sum.1, fun i x => (emb_copy d hf i x).symm⟩
  rw [tc,b.eTraceNorm_eq]
  exact (copy_sum Wave.Laws.spectral.bound V).symm

variable {R : Bracket K}

private lemma criterion (r : R.Complete) (e : Energy.Estimates K)
    (mw : Sampling.Moderate (weight (K := K))) :
    Criterion V V.timeAverage (weightedGauge K) := by
  have w := weak Wave.Laws.spectral e (fun ρ t => good ρ t)
  have s := Sampling.theorem_proof _ _ _ mw w
  let L (ρ : UDual K) := TC.ofFiniteDom ℂ ρ.Space ρ.Space
  have h ρ x : eTraceNorm x = ‖L ρ x‖ₑ := TC.eTraceNorm_val (L ρ x)
  have cmp := gauge_compare L h s
  refine ⟨fun hf => R.eval r mw.one_le hf, ⟨?_,?_⟩, fun hm => gauge_mul L h s hm⟩
  · intro T
    obtain ⟨c,hc⟩ := cmp.1 T
    exact ⟨c, fun f hf hb => by rw [← sample_eq_tc V hf]; exact hc f hf hb⟩
  · intro T
    obtain ⟨c,hc⟩ := cmp.2 T
    exact ⟨c, fun f hf hb => by rw [← sample_eq_tc V hf]; exact hc f hf hb⟩

end criterion

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [Wave K] [WaveContact K]

private lemma fourier (e : Energy.Estimates K)
    (mw : Sampling.Moderate (weight (K := K))) : FourierLaw K := by
  refine ⟨?_, mw.meas, gauge_add mw, fun _ c => gauge_smul _ c⟩
  intro ρ t
  have g := good ρ t
  rw [weight_eq e ρ t g]
  have c := g.smooth.continuous
  have m : Measurable (fun z => (loss ρ t z : ℝ≥0∞)) := by unfold loss; fun_prop

  congr 1
  unfold Bracket.nearOmega
  simp_rw [← lintegral_indicator Energy.near_meas]
  exact WaveContact.omega_lintegral (m.indicator Energy.near_meas)

public theorem conclusion
    [IsProbabilityMeasure (SU2.poissonMeasure 1)]
    [FullLocal K] [FullLocalBasic K] [FullFiniteContact K] [FullArchContact K]
    [Wave.Laws K] [Wave.Tails K] [Reg.Absolute K] (m : Reg.ArchMass K)
    (mw : Sampling.Moderate (weight (K := K)))
    (H : Harmonic K) [Wave.Realizes H.toHilbRep] [Wave.AllTests H.toHilbRep] :
    Conclusion H := by
  have w := Wave.Laws.basic (K := K)
  have := w.finite.sigmaFinite
  have e := Energy.estimates m w
  obtain ⟨R,s,r⟩ := bracket (K := K)
  obtain ⟨C,b⟩ := omega_abs (K := K) finiteCost infiniteCost
  have d := defectBound e (fun ρ t => good ρ t) (fun ρ t => tame ρ t) b
  exact conclusion_of w m (criterion _ r e mw)
    (R.diagonal r (R.mean w s d) mw.one_le) (fourier e mw)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc

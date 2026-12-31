module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.ExtensionAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reg.ArchMass
public import OAI.NumberTheory.Langlands.FiniteOffOne
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveContact.Wave
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Criteria
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Average.Density
import OAI.NumberTheory.Langlands.Schatten.Trace
import OAI.NumberTheory.Langlands.Deduction

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc

open FundamentalCurve TimeGroup _root_.MeasureTheory Set _root_.Filter _root_.Topology Schatten
open scoped ContDiff NNReal ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [HasContact K]
  {V : HilbRep (TimeGroup K)}
  {f g : TimeGroup K → ℂ}
  {A : (TimeGroup K → ℂ) → V →L[ℂ] V}
  {T : ℝ}

open Reg

variable {W : Gauge K} [Wave K]

omit [Stabilizers K] [HasContact K] in
private lemma clear_dom (ha : Average V A) (h : Criterion V A W)
    (fin : FiniteOffOne (Wave.omega K)) (bd : DiagonalBound W) :
    Dom W (fun f => ∫⁻ z, ‖clear f z‖ₑ ∂Wave.omega K) := by
  let S := {z : TimeGroup K | |z.1.toAdd| < 1/2}
  have ho : IsOpen S := isOpen_lt (by fun_prop) continuous_const
  let d : Gauge K := fun f => ∫⁻ z in S, ‖f z - f 1‖ₑ ∂Wave.omega K
  have hd : Dom W d := bd
  let b (z : TimeGroup K) := bump z.1.toAdd
  have hb : Test b := test_of_cyl test_bump
  have db : d b < ⊤ := hd.lt_top hb
    (h.compare.2.lt_top hb (ha.traceClass test_bump))
  have hs : Dom W (fun f => d b * ‖f 1‖ₑ) :=
    (Dom.of_le (fun _ hf => h.eval hf 1)).const _ db
  let μ := (Wave.omega K).restrict Sᶜ
  have : IsFiniteMeasureOnCompacts μ := by
    constructor
    intro t ht
    rw [show μ t = Wave.omega K (t ∩ Sᶜ) from Measure.restrict_apply ht.measurableSet]
    exact fin.lt_top (ht.inter_right ho.isClosed_compl)
      (fun hz => hz.2 (by simp [S]))
  have hm := h.mass (continuous_const (y := (1 : ℂ))) μ
  simp only [one_mul] at hm

  refine ((hd.add hs).add hm).mono fun f hf => ?_
  dsimp only [d]
  rw [← lintegral_add_compl _ ho.measurableSet]
  apply add_le_add
  · rw [← lintegral_mul_const' _ _ (enorm_ne_top),
      ← lintegral_add_left (show Measurable (fun z => f z - f 1) from hf.cont.measurable.sub measurable_const).enorm]
    apply lintegral_mono
    intro z
    dsimp only
    rw [← enorm_mul,show clear f z = (f z - f 1) - (b z - b 1)*f 1 by
      simp [clear,b,sub_mul]]
    exact enorm_sub_le
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem ho.measurableSet.compl] with z hz
    simp [clear,bump_vanish (le_of_not_gt hz)]

private lemma reg_bound [WaveContact K] (m : ArchMass K) (ha : Average V A)
    (h : Criterion V A W) (fin : FiniteOffOne (Wave.omega K)) (bd : DiagonalBound W) :
    Dom W regNorm ∧ (∀ f, Test f → W f < ⊤ → Admits f) := by
  have hd := clear_dom ha h fin bd
  have meas (f : TimeGroup K → ℂ) (hf : Test f) : Measurable (clear f) :=
    (hf.cont.sub ((test_of_cyl test_bump).cont.smul continuous_const)).measurable
  have int (f) (hf : Test f) (hw : W f < ⊤) : Integrable (clear f) (Wave.omega K) :=
    ⟨(meas _ hf).aestronglyMeasurable,hd.lt_top hf hw⟩
  refine ⟨?_,fun f hf hw => let h' := integral_reg m (int f hf hw); ⟨h'.1,h'.2.1⟩⟩

  let c : ℂ := 2 * archDist 0 bump
  have hc : Dom W (fun f => ‖c‖ₑ * ‖f 1‖ₑ) :=
    (Dom.of_le (fun _ hf => h.eval hf 1)).const _ (enorm_lt_top)
  refine (hc.add hd).mono_finite fun f hf hw => ?_
  have hA : MeasurableSet (archFiber K) := measurableSet_placeFiber ..
  have hm : placeMeasure K (archFiber K) = 1 := placeMeasure_apply ..
  have hI : ∫⁻ x, (archFiber K).indicator (fun _ => ‖c‖ₑ * ‖f 1‖ₑ) x ∂placeMeasure K =
      ‖c‖ₑ * ‖f 1‖ₑ := by rw [lintegral_indicator hA,setLIntegral_const,hm,mul_one]
  dsimp only [regNorm]
  rw [← hI,WaveContact.omega_lintegral (meas _ hf).enorm,
    ← lintegral_add_left (measurable_const.indicator hA)]
  apply lintegral_mono_ae
  filter_upwards [WaveContact.ae_integrable (int _ hf hw)] with x hx
  rw [(reg_clear m hx).2]
  refine (enorm_add_le _ _).trans (add_le_add ?_ (enorm_integral_le_lintegral_enorm _))
  by_cases hx : x ∈ archFiber K <;> simp [hx,c,enorm_mul]


omit [Wave K] in
lemma reg_sub (x : PlacePt K)
    (hf : Integrable (regSub x.rational f) x.symContact)
    (hg : Integrable (regSub x.rational g) x.symContact) :
    Integrable (regSub x.rational (f-g)) x.symContact ∧
    x.reg (f-g) = x.reg f - x.reg g := by
  unfold PlacePt.reg
  rw [show regSub x.rational (f-g) = regSub x.rational f - regSub x.rational g by
    ext1; simp only [regSub, Pi.sub_apply, smul_sub]; abel]
  refine ⟨hf.sub hg,?_⟩
  rw [integral_sub' hf hg, Pi.sub_apply,smul_sub]
  abel

omit [Wave K] in
lemma Admits.total_sub (hf : Admits f) (hg : Admits g) : total (f-g) = total f - total g := by
  rw [total,total,total,← integral_sub hf.int hg.int]
  apply integral_congr_ae
  filter_upwards [hf.ae,hg.ae] with x hx hy using (reg_sub x hx hy).2

theorem extension [WaveContact K] (m : ArchMass K) (ha : Average V A)
    (h : Criterion V A W)
    (fin : FiniteOffOne (Wave.omega K)) (bd : DiagonalBound W)
    {pole : TimeGroup K → ℂ} (hp : Continuous pole)
    (hs : ∀ f, CylTest f → total f = (∫ z, pole z * f z ∂kappa K) - trace (A f)) :
    Extension V A W pole := by
  have ⟨hreg,hAdm⟩ := reg_bound m ha h fin bd
  have adm (f) (hf : Test f) (ht : IsTraceClass (A f)) : Admits f :=
    hAdm _ hf (h.compare.2.lt_top hf ht)
  refine ⟨hreg,adm _,?_⟩

  let err (f) := total f - ((∫ z, pole z * f z ∂kappa K) - trace (A f))
  have edom : Dom (tc V A) (fun f => ‖err f‖ₑ) :=
    h.compare.2.trans <| (hreg.add ((h.moment hp).add h.compare.1)).mono_finite (by
      intro f hf hw
      have ht : IsTraceClass (A f) := h.compare.1.lt_top hf hw
      have b : ‖trace (A f)‖ₑ ≤ tc V A f := by
        rw [tc, ← ht.ofReal_traceNorm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ht.norm_trace_le
      refine enorm_sub_le.trans (add_le_add (enorm_integral_le_lintegral_enorm _) ?_)
      exact enorm_sub_le.trans (add_le_add le_rfl b))
  intro f hf ht
  obtain ⟨T,hT⟩ := hf.box
  obtain ⟨c,hc⟩ := edom (T+1)
  apply sub_eq_zero.mp
  change err f = 0
  rw [← enorm_eq_zero]
  apply le_antisymm _ zero_le
  rw [← mul_zero (c : ℝ≥0∞)]
  have lim : Tendsto (fun ε => (c : ℝ≥0∞) * ε) (𝓝[>] 0) (𝓝 (c * (0 : ℝ≥0∞))) :=
    (ENNReal.continuous_const_mul ENNReal.coe_ne_top).continuousWithinAt
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨g,hg,hb,hε⟩ := ha.density hf hT ht hε
  have hg' := test_of_cyl hg
  have E : err f = err (f-g) := by
    have tg := ha.traceClass hg
    dsimp only [err]
    simp_rw [Pi.sub_apply,mul_sub]
    rw [(adm _ hf ht).total_sub (adm _ hg' tg),
      integral_sub (hf.mul hp).int (hg'.mul hp).int,
      ha.sub hf hg',ht.trace_sub tg,hs g hg]
    abel
  rw [E]
  exact (hc _ (hf.sub hg') ((hT.mono (by linarith)).sub hb)).trans
    (mul_le_mul_right hε.le _)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc

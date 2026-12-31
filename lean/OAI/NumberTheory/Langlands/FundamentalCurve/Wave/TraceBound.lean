module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Laws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Realizes
public import OAI.NumberTheory.Langlands.HilbRep.HarmonicAverage
public import OAI.NumberTheory.Langlands.Schatten.Basic
import OAI.NumberTheory.Langlands.ModeWeight
import OAI.NumberTheory.Langlands.TimeMode.ModeRapid
import OAI.NumberTheory.Langlands.TimeMode.TraceBlock
import OAI.NumberTheory.Langlands.Cyl
import OAI.NumberTheory.Langlands.Schatten.Block
import OAI.NumberTheory.Langlands.SchattenFinite
import OAI.LieTheory.Langlands.SmoothBasic
import OAI.LieTheory.Langlands.Jet
import OAI.NumberTheory.Langlands.LieCompact

/-!
# Trace norm estimates in the proof of P2 fc:flow:alltests
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open LieTheory.Langlands

open TimeGroup _root_.MeasureTheory Schatten

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [Wave K] [Laws K]
  (V : HilbRep (TimeGroup K)) [Realizes V]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G] (π : K →ₜ* G) (hs : Function.Surjective π)

omit [Laws K] in
private lemma blocks {f : TimeGroup K → ℂ} (hf : CylTest f) :
    Blocks (decomp V).emb (decomp V).emb (V.timeAverage f)
      (fun i ↦ i.1.traceBlock f) := by
  let d := decomp V
  have hi : Integrable f (kappa K) :=
    hf.continuous.integrable_of_hasCompactSupport hf.hasCompactSupport
  refine ⟨d.sum, d.sum.OrthogonalFamily, fun i a ↦ ?_⟩
  have hj : Integrable (fun z ↦ f z • i.1.act z⁻¹ a) (kappa K) :=
    (hf.continuous.smul ((i.1.urep.continuous_act a).comp
      continuous_inv)).integrable_of_hasCompactSupport hf.hasCompactSupport.smul_right
  rw [V.timeAverage_apply hf.continuous hf.hasCompactSupport, TimeMode.traceBlock_apply _ hi]
  refine Eq.trans ?_ ((d.emb i).toContinuousLinearMap.integral_comp_comm hj)
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
    change _ = d.emb i (f z • _)
    rw [map_smul, d.emb_act])

omit [Wave K] [Laws K] in
private lemma single {w : TimeMode K → ℝ} (wp : ∀ p, 0 ≤ w p)
    {n : ℕ}
    (hw : ∀ (ρ : UDual G) (t : ℝ),
      ρ.dim ≤ w ⟨ρ.comp π hs, t⟩ * (1 + ρ.casimir + t^2)^n)
    {f : TimeGroup G → ℂ} (hf : Integrable f (kappa G)) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ (p : TimeMode G) (v : p.Space),
      (1 + p.1.casimir + p.2^2)^n *
        ‖∫ z, f z • p.act z⁻¹ v ∂kappa G‖ ≤ M * ‖v‖)
    (q : TimeMode K) :
    traceNorm (q.traceBlock (f ∘ map π)) ≤ w q * M := by
  by_cases hm : ∃ ρ : UDual G, ρ.comp π hs = q.1
  · rcases q with ⟨σ,t⟩
    obtain ⟨ρ,h⟩ := hm
    change _ = σ at h
    subst σ
    refine (TimeMode.traceNorm_traceBlock_pull π hs ρ t hf).trans ?_
    let p : TimeMode G := ⟨ρ,t⟩
    let r := (1 + ρ.casimir + t^2)^n
    have hr : 0 < r := pow_pos (by have := ρ.casimir_nonneg; positivity) _
    have he : ‖p.traceBlock f‖ ≤ M / r :=
      (p.traceBlock f).opNorm_le_bound (div_nonneg hM hr.le) fun v ↦ by
        rw [div_mul_eq_mul_div, le_div_iff₀' hr, TimeMode.traceBlock_apply _ hf]
        exact hb p v
    refine (mul_le_mul_of_nonneg_right (hw _ t) (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀' hr).mp he) (wp _)
  · rw [q.traceBlock_pull_zero π hs (fun ρ h ↦ hm ⟨ρ,h⟩) hf, traceNorm_zero]
    exact mul_nonneg (wp _) hM

include hs in
public theorem trace_bound {s : Set (TimeGroup G)} (hc : IsCompact s) :
    ∃ (m : ℕ) (B : ℝ), ∀ {f : TimeGroup G → ℂ}, IsGroupTest f → tsupport f ⊆ s →
      IsTraceClass (V.timeAverage (f ∘ map π)) ∧
      traceNorm (V.timeAverage (f ∘ map π)) ≤ B * smoothNorm m f := by
  obtain ⟨n,w,wp,hW,hw⟩ := exists_mode_weight π hs _ (freq_eq_mult V)
  obtain ⟨C,hC,hb⟩ := TimeMode.rapid hc n
  let W (i : (decomp V).Index) := w i.1
  refine ⟨2*n, (∑' i, W i) * C, fun {f} hf ht ↦ ?_⟩
  have hi : Integrable f (kappa G) :=
    hf.smooth.continuous.integrable_of_hasCompactSupport hf.hasCompactSupport
  let M := C * smoothNorm (2*n) f
  have hM : 0 ≤ M := mul_nonneg hC (smoothNorm_nonneg ..)
  have h (i : (decomp V).Index) :
      traceNorm (i.1.traceBlock (f ∘ map π)) ≤ W i * M :=
    single π hs wp hw hi hM (hb hf.smooth ht) i.1
  change Summable W at hW
  have ha := blocks V (cylTest_map hf π)
  have tt := ha.isTraceClass_iff.mpr ⟨fun _ ↦ isTraceClass_of_finite_dom _,
    (hW.mul_right M).of_nonneg_of_le (fun _ ↦ traceNorm_nonneg _) h⟩
  refine ⟨tt, ?_⟩
  rw [mul_assoc]
  exact hasSum_le h (ha.hasSum_traceNorm tt) (hW.hasSum.mul_right M)

public theorem time_traceClass {f : TimeGroup K → ℂ} (hf : CylTest f) :
    IsTraceClass (V.timeAverage f) := by
  obtain ⟨q,g,hg,rfl⟩ := hf.eventually.exists
  obtain ⟨_,_,h⟩ := trace_bound V q.proj q.proj_surjective hg.hasCompactSupport
  exact (h hg le_rfl).1

public theorem hasSum_time_trace {f : TimeGroup K → ℂ} (hf : CylTest f) :
    HasSum (fun i : (decomp V).Index ↦ ∫ z, f z * i.1.char z⁻¹ ∂kappa K)
      (trace (V.timeAverage f)) := by
  have hi : Integrable f (kappa K) :=
    hf.continuous.integrable_of_hasCompactSupport hf.hasCompactSupport
  simpa only [TimeMode.trace_traceBlock _ hi] using
    (blocks V hf).hasSum_trace (time_traceClass V hf)

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave

module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom.Rate
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Transverse
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.SmoothProof
import OAI.NumberTheory.Langlands.Schatten.Trace

/-!
# Closing calibration by transverse cutoff

Paper 3 §26
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom

open _root_.MeasureTheory CompactlySupported TimeGroup _root_.Filter _root_.Topology Schatten FundamentalCurve

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable [Wave K] {H : Harmonic K} [Wave.AllTests H.toHilbRep]

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma bound {b c : C_c(TimeGroup K, ℂ)} (tb : CylTest b) (tc : CylTest c) :
    edist (H.graphSTr c) (H.graphSTr b) ≤ error H b c := by
  have p := graphOp_traceClass H b tb
  have q := graphOp_traceClass H c tc
  rw [edist_comm, edist_eq_enorm_sub, H.graphSTr_eq, H.graphSTr_eq,
    sub_sub_sub_comm, add_sub_add_comm, ← p.trace_sub q]
  refine (enorm_sub_le ..).trans (add_le_add (enorm_add_le ..) ?_)
  rw [← ofReal_norm, ← (p.sub q).ofReal_traceNorm]
  exact ENNReal.ofReal_le_ofReal (p.sub q).norm_trace_le

variable [(land K).DivPull] [Nontrivial H] [LocalReg K]

omit [LocalReg K] in
private lemma trace_miss (g : Geometry H)
    (b : C_c(TimeGroup K, ℂ)) (tb : CylTest b) (hb : 1 ∉ tsupport b) :
    H.graphSTr b = ∫ x, bar x b ∂placeMeasure K := by
  obtain ⟨u,-,hu,e,-⟩ := transverse g b hb (graphOp_traceClass H b tb)
  have z := image_eq_zero_of_notMem_tsupport hb
  have eq x : bar x b = u x := (bar_vanish x z).trans (hu x).2.symm
  simp_rw [eq]; exact e

theorem trace_vanish (g : Geometry H) (h : Cutoff H)
    (b : C_c(TimeGroup K, ℂ)) (tb : CylTest b) (z : b 1 = 0) :
    H.graphSTr b = ∫ x, bar x b ∂placeMeasure K := by
  obtain ⟨c,tc,r,-,u,s,hs,k⟩ := h b tb z
  have t : Tendsto (fun ε => H.graphSTr (c ε)) (𝓝[>] 0) (𝓝 (H.graphSTr b)) :=
    tendsto_iff_edist_tendsto_0.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds r.tendsto (fun _ => zero_le) (fun ε => bound tb (tc ε).1))
  apply tendsto_nhds_unique t
  simp_rw [fun ε => trace_miss g _ (tc ε).1 (tc ε).2.1]
  let S := ⋃ p ∈ s, placeFiber K (.id ℚ) p
  have co : IsCompact S := hs.isCompact_biUnion fun p _ => isCompact_placeFiber ..
  apply tendsto_integral_filter_of_dominated_convergence (S.indicator (fun x => ‖bar x b‖+1))
  · exact Eventually.of_forall fun ε => (localDiag _ (tc ε).1).continuous.aestronglyMeasurable
  · filter_upwards [u 1 one_pos] with ε he
    refine ae_of_all _ fun x => ?_
    by_cases hx : x.rational ∈ s
    · rw [Set.indicator_of_mem (show x ∈ S from Set.mem_iUnion₂.mpr ⟨_,hx,rfl⟩)]
      apply sub_le_iff_le_add'.mp
      exact ((norm_sub_norm_le _ _).trans (by simpa [← dist_eq_norm] using (he x).le))
    · rw [(k x hx).2, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
  · exact (integrable_indicator_iff co.measurableSet).mpr
      (((localDiag _ tb).continuous.norm.add continuous_const).continuousOn
        |>.integrableOn_compact co)
  · exact ae_of_all _ fun x => Metric.tendsto_nhds.mpr fun δ d =>
      (u δ d).mono fun _ g => g x

variable [WaveContact K] [Wave.Tails K]

/-- From geometry and cutoff estimates the regularized wave identity reduces to a single
scalar calibration. This route via `trace_vanish` corresponds to the kernel proof of §26;
`Reg.absolute` (for P2) takes the Lévy rule for even tests as input instead. -/
theorem absolute (g : Geometry H) (h : Cutoff H)
    (m : Reg.ArchMass K) (w : Wave.Basic (Wave.L K) (Wave.omega K))
    (c : Reg.Calibrated K) : Reg.Absolute K := by
  refine Reg.absolute_of w c m fun f tf z _ => ?_
  let d (x : TimeGroup K) := Real.exp (-(x.1.toAdd / 2)) • f x
  have td : CylTest d :=
    tf.smul_left (cylSmooth_of_time (f := fun t => Real.exp (-(t/2))) (by fun_prop))
  let b : C_c(TimeGroup K, ℂ) := ⟨⟨d,td.continuous⟩,td.hasCompactSupport⟩
  have bz : b 1 = 0 := by change d 1 = 0; simp [d,z]
  have n : normalize b = f := by
    ext x
    change _ • d x = f x
    unfold d
    rw [smul_smul, ← Real.exp_add]
    simp
  have e : Wave.L K f = H.graphSTr b := by
    rw [← n, H.graphSTr_eq]
    exact graph_wave H b td
  have cl : Reg.clear f = f := by ext; simp [Reg.clear,z]
  rw [e, trace_vanish g h b td bz]
  simp_rw [bar, n]
  rw [(Reg.integral_reg m (Reg.integrable_clear tf)).2.2, z, smul_zero, zero_add, cl]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom

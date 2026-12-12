module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.LowerSemicontinuity
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Trivialization
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.CoarseConvergence

/-!
# Semicontinuity for varying targets

Proof of Cloud, following *Arithmetic estimates*: pass each coarse-mesh test to the limit.
Revision: expose passing of coarse terms.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

open UL

universe u v

theorem CoarseConvergence.of_prerequisites [SweepEstimates.{u,v}] : CoarseConvergence.{u,v} := by
  constructor
  intro K U X _ _ _ _ _ _ S _ _ _ _ o _ h f g hf hg lim
  have du : TendstoUniformly
      (fun i (z : S × S) => dist (f i z.1) (f i z.2))
      (fun z => dist (g z.1) (g z.2)) U :=
    (lim.comp continuous_fst).tendstoUniformly_dist (lim.comp continuous_snd)
      (hg.comp continuous_fst) (hg.comp continuous_snd)
  have osc (s : Set S) : Tendsto (fun i => diam ((f i) '' s)) U (𝓝 (diam (g '' s))) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformly_iff.mp du _ (half_pos hε)] with i hi
    rw [Real.dist_eq]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
    refine ⟨osc_shift _ _ _ hg (by positivity) (fun x y => ?_),
      osc_shift _ _ _ (hf i) (by positivity) (fun x y => ?_)⟩
    all_goals
      specialize hi (x,y)
      simp only [Real.dist_eq, abs_lt] at hi
      linarith only [hi]
  exact ⟨osc,fun P hp => (SweepEstimates.up U o).fee_lim h hp (fun _ => lim.point _)⟩

lemma cloud [SweepEstimates.{u,v}] {K : Type u} (U : Ultrafilter K) {X : K → Type v}
      [∀ i, MetricSpace (X i)] [∀ i, WSpace (X i)] [∀ i, Space (X i)]
      [∀ i, CompleteSpace (X i)] [∀ i, DiskSpace (X i)] [∀ i, PureSpace (X i)]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    (o : ∀ i, X i) [WSpace (UL U o)] (h : Agrees U o)
    {f : ∀ i, S → X i} {g : S → UL U o}
    (hf : ∀ i, Continuous (f i)) (hg : Continuous g) (lim : LimC f g) :
    cost g ≤ (U.map fun i => cost (f i)).lim := by
  obtain ⟨osc,w⟩ := CoarseConvergence.of_prerequisites.pass U o h hf hg lim
  refine iSup_le fun ι => iSup_le fun _ => iSup_le fun P => iSup_le fun hp => ?_
  have tf := w P (hp.puff_base widening_pos.le)
  have tp : Tendsto (fun i => penalty P (f i)) U (𝓝 (penalty P g)) := by
    let := Fintype.ofFinite ι
    simp only [penalty, tsum_fintype]
    exact tendsto_const_nhds.mul (tendsto_finsetSum _ (fun _ _ => (osc _).pow 2))
  have tg : Tendsto (fun i => cost (f i)) U (𝓝 (U.map fun i => cost (f i)).lim) :=
    Ultrafilter.le_nhds_lim _
  exact le_of_tendsto_of_tendsto' (ENNReal.tendsto_ofReal (tf.sub tp)) tg fun i => envelope hp (f i)

lemma zoom_pure [Spring.{v,v}] {s : ℝ} [Fact (0 < s)]
    (X : Type v) [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X]
    [DiskSpace X] [PureSpace X] : PureSpace (Zoom s X) := by
  have hs : 0 < s := Fact.out
  exact Spring.pure Zoom.wMap_val (inv_pos.mpr hs) fun a b => by
    rw [Zoom.dist_def, inv_mul_cancel_left₀ hs.ne']

theorem Cloud.of_prerequisites [SweepEstimates.{u,v}] [Spring.{v,v}] : Cloud.{u,v} := by
  refine ⟨cloud, ?_⟩
  intro K U X _ _ _ _ _ _ S _ _ _ _ r _ o _ h f g hf hg lim
  have (i : K) : PureSpace (Zoom (r i) (X i)) := zoom_pure _
  have H (i : K) : cost ((Zoom.mk : _ → Zoom (r i) (X i)) ∘ f i) =
      ENNReal.ofReal (r i ^ 2) * cost (f i) := by
    have : Nonempty (X i) := ⟨(o i).val⟩
    exact cost_similarity _ _ _ (Fact.out (p := 0 < r i)).le (fun _ _ => rfl) Zoom.wMap_mk
  simp_rw [← H]
  exact cloud U o h (fun i => Zoom.continuous_mk.comp (hf i)) hg lim

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery

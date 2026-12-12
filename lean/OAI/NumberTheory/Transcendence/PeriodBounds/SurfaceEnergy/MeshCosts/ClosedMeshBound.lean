module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.MeshSemicontinuity
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.ConformalMeshes
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SignedBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.UniformUltralimits
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.LowerSemicontinuity

/-!
# Closed mesh LSC
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter
open scoped Topology
universe u v

theorem LimitExistence.of_prerequisites [ConformalMeshes] [SweepEstimates.{u,v}] [Letters.{max u v}] [Mint.{max u v}]
    [MeshGluing.Principle.{v}] [MeshGluing.Principle.{max u v}] [BoundaryRecovery.{v}] [CuspComparison.{v}] :
    LimitExistence.{u,v} where
  rise {κ X} _ _ _ _ _ _ {B} hB {U o} _ hU := by
    have ne (i : κ) : Nonempty (X i) := ⟨o i⟩
    have up := SweepEstimates.up U o
    have := up.complete
    have := up.disk hU
    have := up.pure hU
    obtain ⟨C,hC⟩ := minted (UL U o)
    refine ⟨C,hC, fun i => (hB i).toLocal, ?_⟩
    intro ι _ M hc g hg A f h hA hf x hx
    obtain ⟨S,_,_,_,p,hp⟩ := ConformalMeshes.realize hc hg
    have q := hp.toPresents
    have := q.compact
    obtain ⟨F,hF⟩ := q.desc hf
    obtain ⟨G,hG⟩ := UL.ev_choice (hA.mono fun _ hi => q.desc hi)
    obtain ⟨_,lip⟩ := h.faceLip
    obtain ⟨_,ev⟩ := h.lip
    have x0 : 0 ≤ x := ge_of_tendsto hx (ev.mono fun i hi =>
      ((as_faces (hB i).toLocal).range M hg hi).1)
    rw [← ENNReal.ofReal_le_ofReal_iff x0, hC.accept hp F lip hF]
    apply le_of_forall_lt_imp_le_of_dense
    intro r hr
    have cont : Continuous F :=
      q.continuous_iff.mpr fun j => (lip j).continuousOn.congr (hF j)
    have co : ∀ᶠ i in U, Continuous (G i) := by
      filter_upwards [ev,hG] with i hi eq
      exact q.continuous_iff.mpr fun j => (hi j).continuousOn.congr (eq j)
    have low := cost_lsc hU co cont (h.descends q hG hF) hr
    refine ge_of_tendsto (ENNReal.tendsto_ofReal hx) ?_
    filter_upwards [ev,hG,low] with i hi eq low
    rw [(BoundaryRecovery.coin (hB i)).accept hp (G i) hi eq]
    exact low.le

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts

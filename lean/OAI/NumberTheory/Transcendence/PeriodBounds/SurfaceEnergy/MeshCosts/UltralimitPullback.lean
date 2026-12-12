module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PrimitiveStability
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.IsometricTargets
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FiniteCostEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.PullbackTensor
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.LiftedIsometries
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FaceStability
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SmoothMetrics

/-!
# Mirror transfer

Face convergence via LSC applied twice. Coast convergence via FiniteCostEstimates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter
open scoped Topology
universe u v w

variable {X : Type u} [MetricSpace X]
  {κ : Type v} {Y : κ → Type w} [∀ i, MetricSpace (Y i)]
  {U : Ultrafilter κ} {o : ∀ i, Y i}
  {B : ∀ i, Form (Y i)} {D : Form (UL U o)}
  {h : ∀ i, X → Y i} {e : X → UL U o}

private lemma restore {A : ∀ i, ℂ → Y i} {f : ℂ → UL U o}
    (hf : Tow A f) (burn : LimitBounds B D) (n : Bool) {g} (hg : Good g)
    (hle : ∀ i, energy g (A i) patch ≤ energy g f patch) :
    Tendsto (fun i => (B i).faceJ n g (A i)) U (𝓝 (D.faceJ n g f)) := by
  obtain ⟨a,ha,ha'⟩ := burn.face hf n hg
  obtain ⟨b,hb,hb'⟩ := burn.face hf (!n) hg
  have le : a+b ≤ D.faceJ n g f + D.faceJ (!n) g f := by
    refine le_of_tendsto' (ha'.add hb') (fun i => ?_)
    cases n <;> simp [Form.faceJ] <;> linarith only [hle i]
  rwa [show D.faceJ n g f = a by linarith only [ha,hb,le]]

private lemma all_faces [CuspComparison.{u}] [CuspComparison.{w}] [Scale.{u,max v w}]
    [Space X] [CompleteSpace X] [Nonempty X]
    [∀ i, Space (Y i)] [∀ i, CompleteSpace (Y i)]
    (hh : ∀ i, LipschitzWith 1 (h i)) (he : Isometry e)
    (heh : ∀ x, UL.Lim (fun i => h i x) (e x)) (burn : LimitBounds B D)
    (n : Bool) {g} (hg : Good g) {f} (hf : Thick f) :
    Tendsto (fun i => (B i).faceJ n g (h i ∘ f)) U (𝓝 ((drawn D e 1).faceJ n g f)) := by
  rw [(draws_one he).faceJ, one_pow, one_mul]
  refine restore ⟨?_,fun z _ => heh (f z)⟩ burn n hg ?_
  · exact ⟨_, .of_forall fun i => (hh i).comp_lipschitzOnWith hf.choose_spec⟩
  intro i
  have : Nonempty (Y i) := ⟨o i⟩
  change energy g (h i ∘ f) patch ≤ energy g (e ∘ f) patch
  rw [← show energy g f patch = energy g (e ∘ f) patch by
    simpa using (draws_one he).energy_eq g f patch]
  have hr := CuspComparison.dir.{u} hg hf
  have hl := CuspComparison.dir hg (hf.post (hh i))
  unfold IntegrableOn at hr hl
  unfold energy
  refine integral_mono_ae hl hr ?_
  have hf' : LocallyLipschitzOn patch f :=
    fun _ _ => ⟨_,_,self_mem_nhdsWithin,hf.choose_spec⟩
  filter_upwards [ae_hasQAt_qField interior_ae_patch.symm hf'] with z hz
  exact dirichlet_mono hz (.of_forall fun _ => (hh i).dist_le_mul _ _ |>.trans (by simp))

theorem UltralimitPullback.of_prerequisites [CuspComparison.{u}] [CuspComparison.{w}] [Scale.{u,max v w}]
    [Flame.{v,w}] [SweepEstimates.{v,w}] [DilationBounds.{u,max v w}] [FiniteCostEstimates.{u,w}] :
    UltralimitPullback.{u,v,w} where
  mirror := by
    intro X _ _ _ _ _ _ _ κ Y _ _ _ _ _ _ B hB U _ o h hh e he heW heh
    have : ∀ i, Nonempty (Y i) := fun i => ⟨o i⟩
    have ag : Agrees U o := agrees_free U o
    have := (SweepEstimates.up U o).disk ag
    have := (SweepEstimates.up U o).pure ag
    obtain ⟨D,hD,burn,-⟩ := Flame.light hB ag
    have matchedTemperature := DilationBounds.melt heW one_pos (fun _ _ => by rw [he.dist_eq,one_mul]) hD
    refine ⟨_, matchedTemperature.valid, ?_, ?_, ?_⟩
    · intro a b hb hb' ha
      have acts (x : X) : UL.Lim (fun i => b i (h i x)) (e (a x)) :=
        (heh (a x)).congr_dist (by simpa only [dist_comm (h _ _)] using ha x)
      have near : UL.Near U (fun i => b i (o i)) o := by
        let x : X := Classical.ofNonempty
        obtain ⟨C,hC⟩ := (heh x).bounded.symm
        exact UL.Near.trans ⟨C,hC.mono fun i hi => ((hb i).dist_eq ..).le.trans hi⟩ (acts x).bounded
      obtain ⟨c,hc⟩ := carry hb near
      have eq (x : X) : e (a x) = c (e x) := (acts x).unique (hc _ _ (heh x))
      refine matchedTemperature.keeps (Isometry.of_dist_eq ?_) (burn.preserves hb hb' hc) eq
      intro x y
      rw [← he.dist_eq (a x), eq,eq,(hc.isometry hb).dist_eq,he.dist_eq]
    · intro ι _ M g hg f _ hf
      let := Fintype.ofFinite ι
      simp only [Form.meshJ,tsum_fintype]
      exact tendsto_finsetSum _ (fun j _ =>
        all_faces hh he heh burn _ (smooth_iff.mp hg j) ⟨_,hf j⟩)
    · intro _ _ _ _ _ _ _ _ _ _ _ p hp _ hρ f hf ψ hψ hex
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      have h3 : 0 < ε / 3 := by positivity
      obtain ⟨ι,_,d,hd,q,t⟩ := FiniteCostEstimates.pieces.{u,w} hp hf h3
      have lim : Tendsto (fun i => ∑' j, (B i).faceJ false 1 (h i ∘ d j)) U
          (𝓝 (∑' j, (drawn D e 1).faceJ false 1 (d j))) := by
        let := Fintype.ofFinite ι
        simp only [tsum_fintype]
        exact tendsto_finsetSum _ fun j _ => all_faces hh he heh burn _ good_one (hd j)
      filter_upwards [Metric.tendsto_nhds.mp lim _ h3] with i hi
      exact (dist_triangle4 ..).trans_lt ((add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt
        (t (hB i).toLocal (hψ i) (hh i) (hex i)) hi)
        ((dist_comm _ _).le.trans
          (q (h := id) matchedTemperature.valid.toLocal hρ LipschitzWith.id hf.eqv))).trans_eq (by ring))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts

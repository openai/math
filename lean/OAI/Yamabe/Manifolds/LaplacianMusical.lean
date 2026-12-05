module

public import OAI.Yamabe.Manifolds.LaplacianOperators
public import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.IsGram.EndomorphismTrace
import OAI.Yamabe.Manifolds.LaplacianProduct
import OAI.Yamabe.Manifolds.LaplacianLocality
import OAI.Yamabe.Manifolds.LaplacianLinearity
import OAI.Yamabe.Manifolds.Bundle.CovariantDerivative
import OAI.Yamabe.Manifolds.BundleTangentRegularity
import OAI.Yamabe.Manifolds.Riemannian.LeviCivita
import OAI.Yamabe.Manifolds.SmoothVariants

namespace OAI

/-!
# Divergence, codivergence and Laplacian via musical isomorphisms
-/

public section
noncomputable section
open Filter Set Topology
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds

variable {X E V : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [RegularModel X ⊤]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : VectorBundle X V} {g : Riemannian X} {A : VectorConnection X V} {s : Set X} {x : X}

variable {Y : X → E} {α : X → E →L[ℝ] ℝ} {f : X → ℝ}

@[aos A] theorem covariantDivergenceWithin_flat
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hg : g.SmoothMetricWithin 1 s x)
    (hY : (tangentBundle X).SmoothSectionWithin 1 Y s x) :
    covariantDivergenceWithin g (fun x => g x (Y x)) s x = divergenceWithin g Y s x := by
  rw [divergenceWithin, ← hg.isGram.trace_comp]
  refine congrArg (fun H => (g x).trace H) ?_
  ext u : 1
  exact Bundle.covariantDerivativeWithin_flat hs hx (regular_tangentBundle X x).regularWithin hg.smoothSectionWithin (hg.leviCivitaWithin_metric hx hs) hY u

@[aos A] theorem divergenceWithin_sharp
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hg : g.SmoothMetricWithin 1 s x)
    (hα : (tangentBundle X).dual.SmoothSectionWithin 1 α s x) :
    divergenceWithin g (fun x => (g x).inverse (α x)) s x = covariantDivergenceWithin g α s x := by
  rw [← covariantDivergenceWithin_flat hs hx hg (hg.sharp.clm_apply hα)]
  exact Bundle.covariantDivergenceWithin_congr hx .rfl rfl
    (hg.eventually_isGram.mono fun y hy => hy.apply_inverse (α y))

omit [FiniteDimensional ℝ E] in
@[aos] theorem SmoothWithin.smoothSectionWithin_dual_diffWithin {n : ℕ∞}
    (hf : SmoothWithin (n+1) f s x) (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) :
    (tangentBundle X).dual.SmoothSectionWithin n (diffWithin f s) s x := by
  rw [show diffWithin f s = (1 : VectorBundle X ℝ).covariantDerivativeWithin 0 f s from
    funext (fun _ => Bundle.one_covariantDerivativeWithin_zero_conn.symm)]
  exact Bundle.SmoothConnectionWithin.covariantDerivativeWithin (Bundle.smoothConnectionWithin_one_iff.mpr Bundle.smoothSectionWithin_zero) hx hs Bundle.regularWithin_one hf

@[aos A] theorem divergenceWithin_gradient
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hg : g.SmoothMetricWithin 1 s x) (hf : SmoothWithin 2 f s x) :
    divergenceWithin g (gradientWithin g f s) s x = laplacianWithin g f s x := by
  rw [laplacianWithin_eq_covariantDivergenceWithin]
  exact divergenceWithin_sharp hs hx hg (hf.smoothSectionWithin_dual_diffWithin hs hx)

end Yamabe.Manifolds

end

end

end OAI

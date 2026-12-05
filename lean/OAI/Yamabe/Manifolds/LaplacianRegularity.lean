module

public import OAI.Yamabe.Manifolds.LaplacianOperators
public import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Manifolds.LaplacianMusical
import OAI.Yamabe.Manifolds.Bundle.TensorConnection
import OAI.Yamabe.Manifolds.BundleTangentRegularity
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.IsGram.EndomorphismTrace
import OAI.Yamabe.Manifolds.Riemannian.LeviCivita
import OAI.Yamabe.Manifolds.SmoothVariants

namespace OAI

/-!
# Regularity of Laplacian and divergence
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

variable {n : ℕ∞}

@[aos, jet] theorem Bundle.SmoothSectionWithin.derivativeOneForm {α : X → E →L[ℝ] V}
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hP : P.RegularWithin (n+1) s x) (hg : g.SmoothMetricWithin (n+1) s x)
    (hA : P.SmoothConnectionWithin n A s x) (hα : ((tangentBundle X).hom P).SmoothSectionWithin (n+1) α s x) :
    ((tangentBundle X).hom ((tangentBundle X).hom P)).SmoothSectionWithin n (P.derivativeOneFormWithin g A α s) s x :=
  ((hg.smoothConnectionWithin_leviCivitaWithin n hx hs).hom hA hx hs (regular_tangentBundle X x).regularWithin
    (hP.of_le le_add_self)).covariantDerivativeWithin hx hs ((regular_tangentBundle X x).regularWithin.hom hP) hα

@[aos, jet] theorem Bundle.SmoothSectionWithin.hessian {v : X → V}
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hP : P.RegularWithin (n+1+1) s x) (hg : g.SmoothMetricWithin (n+1) s x)
    (hA : P.SmoothConnectionWithin (n+1) A s x) (hv : P.SmoothSectionWithin (n+1+1) v s x) :
    ((tangentBundle X).hom ((tangentBundle X).hom P)).SmoothSectionWithin n (P.hessianWithin g A v s) s x :=
  (hA.covariantDerivativeWithin hx hs hP hv).derivativeOneForm hs hx (hP.of_le le_self_add) hg
    (hA.of_le le_self_add)

@[aos, jet] theorem Bundle.SmoothSectionWithin.covariantDivergence {α : X → E →L[ℝ] V}
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hP : P.RegularWithin (n+1) s x) (hg : g.SmoothMetricWithin (n+1) s x)
    (hA : P.SmoothConnectionWithin n A s x) (hα : ((tangentBundle X).hom P).SmoothSectionWithin (n+1) α s x) :
    P.SmoothSectionWithin n (P.covariantDivergenceWithin g A α s) s x :=
  ((hg.of_le le_self_add).trace P).clm_apply (hα.derivativeOneForm hs hx hP hg hA)

@[aos, jet] theorem Bundle.SmoothSectionWithin.laplacian {v : X → V}
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hP : P.RegularWithin (n+1+1) s x) (hg : g.SmoothMetricWithin (n+1) s x)
    (hA : P.SmoothConnectionWithin (n+1) A s x) (hv : P.SmoothSectionWithin (n+1+1) v s x) :
    P.SmoothSectionWithin n (P.laplacianWithin g A v s) s x :=
  ((hg.of_le le_self_add).trace P).clm_apply (hv.hessian hs hx hP hg hA)

@[aos, jet] theorem Bundle.SmoothSectionWithin.divergence {Y : X → E}
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hg : g.SmoothMetricWithin (n+1) s x) (hY : (tangentBundle X).SmoothSectionWithin (n+1) Y s x) :
    SmoothWithin n (divergenceWithin g Y s) s x := by
  have hgn := hg.of_le (show n ≤ n+1 from le_self_add)
  have hd := (hg.smoothConnectionWithin_leviCivitaWithin n hx hs).covariantDerivativeWithin hx hs (regular_tangentBundle X x).regularWithin hY
  refine (Bundle.smoothSectionWithin_one.mp ((hgn.trace (1 : VectorBundle X ℝ)).clm_apply (hgn.smoothSectionWithin.clm_comp hd))
    ).congr_of_eventuallyEq_insert ?_
  exact hg.eventually_isGram_insert.mono fun y hy => (hy.trace_comp _).symm

@[aos, jet] theorem SmoothWithin.gradient {f : X → ℝ}
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hg : g.SmoothMetricWithin n s x) (hf : SmoothWithin (n+1) f s x) :
    (tangentBundle X).SmoothSectionWithin n (gradientWithin g f s) s x :=
  hg.sharp.clm_apply (hf.smoothSectionWithin_dual_diffWithin hs hx)

@[aos, jet] theorem SmoothWithin.hessian {f : X → ℝ}
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hg : g.SmoothMetricWithin (n+1) s x) (hf : SmoothWithin (n+1+1) f s x) :
    (tangentBundle X).gram.SmoothSectionWithin n (hessianWithin g f s) s x :=
  Bundle.SmoothSectionWithin.hessian hs hx Bundle.regularWithin_one hg (Bundle.smoothConnectionWithin_one_iff.mpr Bundle.smoothSectionWithin_zero) (Bundle.smoothSectionWithin_one.mpr hf)

@[aos, jet] theorem Bundle.SmoothSectionWithin.covariantDivergence_scalar {β : X → E →L[ℝ] ℝ}
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hg : g.SmoothMetricWithin (n+1) s x) (hβ : (tangentBundle X).dual.SmoothSectionWithin (n+1) β s x) :
    SmoothWithin n (covariantDivergenceWithin g β s) s x :=
  Bundle.smoothSectionWithin_one.mp (hβ.covariantDivergence hs hx Bundle.regularWithin_one hg (Bundle.smoothConnectionWithin_one_iff.mpr Bundle.smoothSectionWithin_zero))

@[aos, jet] theorem SmoothWithin.laplacian {f : X → ℝ}
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hg : g.SmoothMetricWithin (n+1) s x) (hf : SmoothWithin (n+1+1) f s x) :
    SmoothWithin n (laplacianWithin g f s) s x :=
  Bundle.smoothSectionWithin_one.mp ((Bundle.smoothSectionWithin_one.mpr hf).laplacian hs hx Bundle.regularWithin_one hg (Bundle.smoothConnectionWithin_one_iff.mpr Bundle.smoothSectionWithin_zero))

end Yamabe.Manifolds

end

end

end OAI

module

public import OAI.Yamabe.Manifolds.LaplacianOperators
public import OAI.Yamabe.Manifolds.ChartCalculus
public import OAI.Yamabe.Manifolds.Bundle.FormCovariantDerivative
import OAI.Yamabe.Manifolds.Bundle.FormCurvature
import OAI.Yamabe.Manifolds.Riemannian.LeviCivita
import OAI.Yamabe.Manifolds.SmoothVariants

namespace OAI

/-!
# Curvature as alternated Hessian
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

omit [FiniteDimensional ℝ V] in
@[aos A] theorem Bundle.derivativeOneFormWithin_skew
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hg : g.SmoothMetricWithin 1 s x)
    (α : X → E →L[ℝ] V) (u w : E) :
    P.derivativeOneFormWithin g A α s x u w - P.derivativeOneFormWithin g A α s x w u =
      P.covariantExteriorWithin A (fun x => Alternating.of1 (α x)) s x ![u,w] := by
  rw [Bundle.covariantExteriorWithin_of1_apply _ _ hx hs _ (g.leviCivitaWithin s), hg.leviCivitaWithin_symm hx hs u w,
    sub_self, map_zero, add_zero]
  rfl

@[aos A] theorem Bundle.hessianWithin_skew
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hP : P.RegularWithin 2 s x) (hg : g.SmoothMetricWithin 1 s x)
    (hA : P.SmoothConnectionWithin 1 A s x) {v : X → V} (hv : P.SmoothSectionWithin 2 v s x) (u w : E) :
    P.hessianWithin g A v s x u w - P.hessianWithin g A v s x w u =
      P.curvatureWithin A s x ![u,w] (v x) :=
  (Bundle.curvatureWithin_eq_skew_hessian hx hs hP hA (g.leviCivitaWithin s) (hg.leviCivitaWithin_symm hx hs) hv u w).symm

@[aos A] theorem hessianWithin_symm
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hg : g.SmoothMetricWithin 1 s x)
    {f : X → ℝ} (hf : SmoothWithin 2 f s x) (u w : E) :
    hessianWithin g f s x u w = hessianWithin g f s x w u := by
  unfold hessianWithin
  rw [← sub_eq_zero, Bundle.hessianWithin_skew (A := 0) hs hx Bundle.regularWithin_one hg
    (Bundle.smoothConnectionWithin_one_iff.mpr Bundle.smoothSectionWithin_zero) (Bundle.smoothSectionWithin_one.mpr hf), Bundle.curvatureWithin_zero_one]
  rfl

end Yamabe.Manifolds

end

end

end OAI

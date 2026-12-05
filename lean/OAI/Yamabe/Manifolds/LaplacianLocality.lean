module

public import OAI.Yamabe.Manifolds.LaplacianOperators
import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Manifolds.Bundle.CovariantDerivative
import OAI.Yamabe.Manifolds.Bundle.VectorSections

namespace OAI

/-!
# Locality of Laplacian and divergence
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

variable {g' : Riemannian X} {A' : VectorConnection X V} {t : Set X}
  {u v : X → V} {α β : X → E →L[ℝ] V} {Y Y' : X → E}

omit [FiniteDimensional ℝ E] in
private theorem leviCivita_congr (hx : x ∈ s) (hg : g =ᶠ[𝓝[s] x] g') :
    g.leviCivitaWithin s x = g'.leviCivitaWithin s x := by
  rw [Riemannian.leviCivitaWithin, Riemannian.leviCivitaWithin, Bundle.covariantDerivativeWithin_congr hx rfl hg, hg.eq_of_nhdsWithin hx]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem Bundle.derivativeOneFormWithin_congr
    (hx : x ∈ s) (hg : g =ᶠ[𝓝[s] x] g') (hA : A x = A' x) (h : α =ᶠ[𝓝[s] x] β) :
    P.derivativeOneFormWithin g A α s x = P.derivativeOneFormWithin g' A' β s x := by
  unfold Bundle.derivativeOneFormWithin
  refine Bundle.covariantDerivativeWithin_congr hx ?_ h
  simp only [VectorConnection.hom, leviCivita_congr hx hg, hA]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem Bundle.covariantDivergenceWithin_congr
    (hx : x ∈ s) (hg : g =ᶠ[𝓝[s] x] g') (hA : A x = A' x) (h : α =ᶠ[𝓝[s] x] β) :
    P.covariantDivergenceWithin g A α s x = P.covariantDivergenceWithin g' A' β s x := by
  unfold Bundle.covariantDivergenceWithin
  rw [Bundle.derivativeOneFormWithin_congr hx hg hA h, hg.eq_of_nhdsWithin hx]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem Bundle.hessianWithin_congr
    (hx : x ∈ s) (hg : g =ᶠ[𝓝[s] x] g') (hA : A =ᶠ[𝓝[s] x] A') (h : u =ᶠ[𝓝[s] x] v) :
    P.hessianWithin g A u s x = P.hessianWithin g' A' v s x := by
  unfold Bundle.hessianWithin
  refine Bundle.derivativeOneFormWithin_congr hx hg (hA.eq_of_nhdsWithin hx) ?_
  filter_upwards [eventually_mem_nhdsWithin, hA, eventually_eventually_nhdsWithin.mpr h]
    with y hy ha he
  exact Bundle.covariantDerivativeWithin_congr hy ha he

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem Bundle.laplacianWithin_congr
    (hx : x ∈ s) (hg : g =ᶠ[𝓝[s] x] g') (hA : A =ᶠ[𝓝[s] x] A') (h : u =ᶠ[𝓝[s] x] v) :
    P.laplacianWithin g A u s x = P.laplacianWithin g' A' v s x := by
  change (g x).trace (P.hessianWithin ..) = (g' x).trace (P.hessianWithin ..)
  rw [Bundle.hessianWithin_congr hx hg hA h, hg.eq_of_nhdsWithin hx]

omit [FiniteDimensional ℝ E] in
theorem divergenceWithin_congr
    (hx : x ∈ s) (hg : g =ᶠ[𝓝[s] x] g') (h : Y =ᶠ[𝓝[s] x] Y') :
    divergenceWithin g Y s x = divergenceWithin g' Y' s x := by
  unfold divergenceWithin
  rw [Bundle.covariantDerivativeWithin_congr hx (leviCivita_congr hx hg) h]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem Bundle.derivativeOneForm_congr
    (hg : g =ᶠ[𝓝 x] g') (hA : A x = A' x) (h : α =ᶠ[𝓝 x] β) :
    P.derivativeOneForm g A α x = P.derivativeOneForm g' A' β x :=
  Bundle.derivativeOneFormWithin_congr (mem_univ _) (hg.filter_mono nhdsWithin_le_nhds) hA
    (h.filter_mono nhdsWithin_le_nhds)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem Bundle.covariantDivergence_congr
    (hg : g =ᶠ[𝓝 x] g') (hA : A x = A' x) (h : α =ᶠ[𝓝 x] β) :
    P.covariantDivergence g A α x = P.covariantDivergence g' A' β x :=
  Bundle.covariantDivergenceWithin_congr (mem_univ _) (hg.filter_mono nhdsWithin_le_nhds) hA
    (h.filter_mono nhdsWithin_le_nhds)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem Bundle.hessian_congr
    (hg : g =ᶠ[𝓝 x] g') (hA : A =ᶠ[𝓝 x] A') (h : u =ᶠ[𝓝 x] v) :
    P.hessian g A u x = P.hessian g' A' v x :=
  Bundle.hessianWithin_congr (mem_univ _) (hg.filter_mono nhdsWithin_le_nhds)
    (hA.filter_mono nhdsWithin_le_nhds)
    (h.filter_mono nhdsWithin_le_nhds)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem Bundle.laplacian_congr
    (hg : g =ᶠ[𝓝 x] g') (hA : A =ᶠ[𝓝 x] A') (h : u =ᶠ[𝓝 x] v) :
    P.laplacian g A u x = P.laplacian g' A' v x :=
  Bundle.laplacianWithin_congr (mem_univ _) (hg.filter_mono nhdsWithin_le_nhds)
    (hA.filter_mono nhdsWithin_le_nhds)
    (h.filter_mono nhdsWithin_le_nhds)

omit [FiniteDimensional ℝ E] in
theorem divergence_congr
    (hg : g =ᶠ[𝓝 x] g') (h : Y =ᶠ[𝓝 x] Y') :
    divergence g Y x = divergence g' Y' x :=
  divergenceWithin_congr (mem_univ _) (hg.filter_mono nhdsWithin_le_nhds)
    (h.filter_mono nhdsWithin_le_nhds)

/-! ## Restriction -/

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
private theorem cov_mono (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (st : s ⊆ t)
    (hv : P.SmoothSectionWithin 1 v t x) (hA : A x = A' x) :
    P.covariantDerivativeWithin A v s x = P.covariantDerivativeWithin A' v t x := by
  unfold Bundle.covariantDerivativeWithin
  rw [diffWithin_mono hx hs hv.smoothWithin st, hA]

omit [FiniteDimensional ℝ E] in
private theorem leviCivita_mono (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (st : s ⊆ t)
    (hg : g.SmoothMetricWithin 1 t x) : g.leviCivitaWithin s x = g.leviCivitaWithin t x := by
  rw [Riemannian.leviCivitaWithin, Riemannian.leviCivitaWithin, cov_mono hs hx st hg.1 rfl]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem Bundle.derivativeOneFormWithin_mono (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (st : s ⊆ t)
    (hg : g.SmoothMetricWithin 1 t x) (h : ((tangentBundle X).hom P).SmoothSectionWithin 1 α t x) :
    P.derivativeOneFormWithin g A α s x = P.derivativeOneFormWithin g A α t x := by
  unfold Bundle.derivativeOneFormWithin
  refine cov_mono hs hx st h ?_
  simp only [VectorConnection.hom, leviCivita_mono hs hx st hg]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem Bundle.covariantDivergenceWithin_mono (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (st : s ⊆ t)
    (hg : g.SmoothMetricWithin 1 t x) (h : ((tangentBundle X).hom P).SmoothSectionWithin 1 α t x) :
    P.covariantDivergenceWithin g A α s x = P.covariantDivergenceWithin g A α t x := by
  unfold Bundle.covariantDivergenceWithin
  rw [Bundle.derivativeOneFormWithin_mono hs hx st hg h]

omit [FiniteDimensional ℝ E] in
theorem Bundle.hessianWithin_mono (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (st : s ⊆ t)
    (ht : UniqueDiffOnLeaves t)
    (hP : P.RegularWithin 2 t x) (hg : g.SmoothMetricWithin 1 t x) (hA : P.SmoothConnectionWithin 1 A t x) (h : P.SmoothSectionWithin 2 v t x) :
    P.hessianWithin g A v s x = P.hessianWithin g A v t x := by
  unfold Bundle.hessianWithin
  rw [← Bundle.derivativeOneFormWithin_mono hs hx st hg (hA.covariantDerivativeWithin (st hx) ht hP h)]
  refine Bundle.derivativeOneFormWithin_congr hx .rfl rfl ?_
  filter_upwards [eventually_mem_nhdsWithin,
    (h.eventually hP).filter_mono (nhdsWithin_mono x st)] with y hy hv
  exact cov_mono hs hy st (hv.of_le (by decide)) rfl

omit [FiniteDimensional ℝ E] in
theorem Bundle.laplacianWithin_mono (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (st : s ⊆ t)
    (ht : UniqueDiffOnLeaves t)
    (hP : P.RegularWithin 2 t x) (hg : g.SmoothMetricWithin 1 t x) (hA : P.SmoothConnectionWithin 1 A t x) (h : P.SmoothSectionWithin 2 v t x) :
    P.laplacianWithin g A v s x = P.laplacianWithin g A v t x :=
  congrArg (fun H => (g x).trace H) (Bundle.hessianWithin_mono hs hx st ht hP hg hA h)

omit [FiniteDimensional ℝ E] in
theorem divergenceWithin_mono (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (st : s ⊆ t)
    (hg : g.SmoothMetricWithin 1 t x) (h : (tangentBundle X).SmoothSectionWithin 1 Y t x) :
    divergenceWithin g Y s x = divergenceWithin g Y t x := by
  unfold divergenceWithin
  rw [cov_mono hs hx st h (leviCivita_mono hs hx st hg)]

/-! ## Within a neighborhood -/

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
private theorem cov_of_mem (h : s ∈ 𝓝 x) (hA : A x = A' x) :
    P.covariantDerivativeWithin A v s x = P.covariantDerivativeWithin A' v univ x := by
  unfold Bundle.covariantDerivativeWithin
  rw [diffWithin_of_mem _ h, hA, diff]

omit [FiniteDimensional ℝ E] in
private theorem leviCivita_of_mem (h : s ∈ 𝓝 x) :
    g.leviCivitaWithin s x = g.leviCivitaWithin univ x := by
  rw [Riemannian.leviCivitaWithin, Riemannian.leviCivitaWithin, cov_of_mem h rfl]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem Bundle.derivativeOneFormWithin_of_mem (h : s ∈ 𝓝 x) :
    P.derivativeOneFormWithin g A α s x = P.derivativeOneForm g A α x := by
  unfold Bundle.derivativeOneForm Bundle.derivativeOneFormWithin
  refine cov_of_mem h ?_
  simp only [VectorConnection.hom, leviCivita_of_mem h]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem Bundle.covariantDivergenceWithin_of_mem (h : s ∈ 𝓝 x) :
    P.covariantDivergenceWithin g A α s x = P.covariantDivergence g A α x :=
  congrArg (fun H => (g x).trace H) (Bundle.derivativeOneFormWithin_of_mem h)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem Bundle.hessianWithin_of_mem (h : s ∈ 𝓝 x) :
    P.hessianWithin g A v s x = P.hessian g A v x := by
  unfold Bundle.hessian Bundle.hessianWithin
  rw [Bundle.derivativeOneFormWithin_of_mem h]
  exact Bundle.derivativeOneForm_congr .rfl rfl
    ((eventually_eventually_nhds.mpr h).mono fun _ hy => cov_of_mem hy rfl)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem Bundle.laplacianWithin_of_mem (h : s ∈ 𝓝 x) :
    P.laplacianWithin g A v s x = P.laplacian g A v x :=
  congrArg (fun H => (g x).trace H) (Bundle.hessianWithin_of_mem h)

omit [FiniteDimensional ℝ E] in
theorem divergenceWithin_of_mem (h : s ∈ 𝓝 x) :
    divergenceWithin g Y s x = divergence g Y x := by
  unfold divergence divergenceWithin
  rw [cov_of_mem h (leviCivita_of_mem h)]

/-! ## Scalar -/

variable {f f' : X → ℝ}

omit [FiniteDimensional ℝ E] in
theorem laplacianWithin_congr (hx : x ∈ s) (hg : g =ᶠ[𝓝[s] x] g') (h : f =ᶠ[𝓝[s] x] f') :
    laplacianWithin g f s x = laplacianWithin g' f' s x :=
  Bundle.laplacianWithin_congr hx hg .rfl h

omit [FiniteDimensional ℝ E] in
theorem laplacian_congr (hg : g =ᶠ[𝓝 x] g') (h : f =ᶠ[𝓝 x] f') :
    laplacian g f x = laplacian g' f' x :=
  Bundle.laplacian_congr hg .rfl h

omit [FiniteDimensional ℝ E] in
theorem laplacianWithin_of_mem (h : s ∈ 𝓝 x) : laplacianWithin g f s x = laplacian g f x :=
  Bundle.laplacianWithin_of_mem h

omit [FiniteDimensional ℝ E] in
theorem laplacianWithin_mono (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (st : s ⊆ t)
    (ht : UniqueDiffOnLeaves t)
    (hg : g.SmoothMetricWithin 1 t x) (hf : SmoothWithin 2 f t x) :
    laplacianWithin g f s x = laplacianWithin g f t x :=
  Bundle.laplacianWithin_mono hs hx st ht Bundle.regularWithin_one hg (Bundle.smoothConnectionWithin_one_iff.mpr Bundle.smoothSectionWithin_zero) hf

omit [FiniteDimensional ℝ E] in
theorem gradientWithin_congr (hx : x ∈ s) (hg : g x = g' x) (h : f =ᶠ[𝓝[s] x] f') :
    gradientWithin g f s x = gradientWithin g' f' s x := by
  rw [gradientWithin, gradientWithin, diffWithin_congr hx h, hg]

omit [FiniteDimensional ℝ E] in
theorem gradientWithin_of_mem (h : s ∈ 𝓝 x) : gradientWithin g f s x = gradient g f x := by
  rw [gradientWithin, diffWithin_of_mem _ h]; rfl

end Yamabe.Manifolds

end

end

end OAI

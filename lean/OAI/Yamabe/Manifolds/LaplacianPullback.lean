module

public import OAI.Yamabe.Manifolds.LaplacianOperators
public import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Manifolds.LaplacianMusical
import OAI.Yamabe.Manifolds.LaplacianLocality
import OAI.Yamabe.Manifolds.Bundle.TensorConnection
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.SmoothWithin.TangentMap
import OAI.Yamabe.Manifolds.BundleTangentRegularity
import OAI.Yamabe.Manifolds.Riemannian.LeviCivita

namespace OAI

/-!
# Naturality of Laplacian and divergence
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
  {g : Riemannian X} {s : Set X} {x : X}

/-! ## Local isometries -/

section Pull
variable {Z F : Type*} [TopologicalSpace Z] [Space Z] [Model Z F]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [RegularModel Z ⊤]
  {t : Set Z} {g' : Riemannian Z} {f : X → Z}
  {P : VectorBundle Z V} {A : VectorConnection Z V}
  (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (ht : UniqueDiffOnLeaves t) (hf : SmoothWithin 2 f s x)
  (hm : ∀ᶠ y in 𝓝[s] x, f y ∈ t)
  (hg' : g'.SmoothMetricWithin 1 t (f x))
  (hi : ∀ᶠ y in 𝓝[s] x, IsGramIso (g y) (g' (f y)) (diffWithin f s y))

include hs hx ht hf hm hg' hi

omit [FiniteDimensional ℝ V] in
theorem Bundle.derivativeOneFormWithin_pull
    (hP : P.RegularWithin 1 t (f x))
    {α : Z → F →L[ℝ] V} (hα : ((tangentBundle Z).hom P).SmoothSectionWithin 1 α t (f x)) (u v : E) :
    (P.pull f).derivativeOneFormWithin g (Connection.pullWithin f s A) (Connection.pullWithin f s α) s x u v =
      P.derivativeOneFormWithin g' A α t (f x) (diffWithin f s x u) (diffWithin f s x v) := by
  have he : g =ᶠ[𝓝[s] x] g'.pullWithin f s := hi.mono fun _ hy => hy.pull_eq.symm
  rw [Bundle.derivativeOneFormWithin_congr hx he rfl .rfl]
  have hd := Riemannian.parallel_pullWithin hx hs ht hf hm
    (hi.self_of_nhdsWithin hx).isInvertible hg'
  have hf1 := hf.of_le (show (1 : ℕ∞) ≤ 2 by decide)
  have hdf := hf.smoothSectionWithin_diffWithin (m := 1) (by decide) hx hs
  have htX : (tangentBundle X).RegularWithin 1 s x := (regular_tangentBundle X x).regularWithin
  have htZ : (tangentBundle Z).RegularWithin 1 t (f x) := (regular_tangentBundle Z (f x)).regularWithin
  unfold Bundle.derivativeOneFormWithin
  change ((tangentBundle X).hom (P.pull f)).covariantDerivativeWithin _
    (fun x => (α ∘ f) x ∘L diffWithin f s x) s x u v = _
  rw [Bundle.covariantDerivativeWithin_comp hx hs htX.self (htZ.pull' hf1 hm).self (hP.pull' hf1 hm).self
    (hα.pull' hf1 hm) hdf _ (Connection.pullWithin f s (g'.leviCivitaWithin t)), hd, hom_pull,
    ← VectorConnection.pullWithin_hom, Bundle.covariantDerivativeWithin_pullWithin' hx hs ht hf1 hm hα]
  simp only [zero_apply, ContinuousLinearMap.comp_zero, add_zero]
  rfl

omit [FiniteDimensional ℝ V] in
theorem Bundle.covariantDivergenceWithin_pull
    (hP : P.RegularWithin 1 t (f x))
    {α : Z → F →L[ℝ] V} (hα : ((tangentBundle Z).hom P).SmoothSectionWithin 1 α t (f x)) :
    (P.pull f).covariantDivergenceWithin g (Connection.pullWithin f s A) (Connection.pullWithin f s α) s x =
      P.covariantDivergenceWithin g' A α t (f x) := by
  have hi' := hi.self_of_nhdsWithin hx
  exact (hi'.trace_map (hi'.isGram_of_target hg'.isGram)
    fun u => (Bundle.derivativeOneFormWithin_pull hs hx ht hf hm hg' hi hP hα u u).symm).symm

theorem Bundle.hessianWithin_pull
    (hP : P.RegularWithin 2 t (f x)) (hA : P.SmoothConnectionWithin 1 A t (f x))
    {v : Z → V} (hv : P.SmoothSectionWithin 2 v t (f x)) (a b : E) :
    (P.pull f).hessianWithin g (Connection.pullWithin f s A) (v ∘ f) s x a b =
      P.hessianWithin g' A v t (f x) (diffWithin f s x a) (diffWithin f s x b) := by
  have h12 : (1 : ℕ∞) ≤ 2 := by decide
  have hft : Tendsto f (𝓝[s] x) (𝓝[t] (f x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hf.continuousWithinAt hm
  have he : (P.pull f).covariantDerivativeWithin (Connection.pullWithin f s A) (v ∘ f) s =ᶠ[𝓝[s] x]
      Connection.pullWithin f s (P.covariantDerivativeWithin A v t) := by
    filter_upwards [eventually_mem_nhdsWithin, hf.eventually,
      eventually_eventually_nhdsWithin.mpr hm, hft.eventually (hv.eventually hP)]
      with y hy hfy hmy hvy
    exact Bundle.covariantDerivativeWithin_pullWithin' hy hs ht (hfy.of_le h12) hmy (hvy.of_le h12)
  unfold Bundle.hessianWithin
  rw [Bundle.derivativeOneFormWithin_congr hx .rfl rfl he]
  exact Bundle.derivativeOneFormWithin_pull hs hx ht hf hm hg' hi (hP.of_le h12)
    (hA.covariantDerivativeWithin (hm.self_of_nhdsWithin hx) ht hP hv) _ _

theorem Bundle.laplacianWithin_pull
    (hP : P.RegularWithin 2 t (f x)) (hA : P.SmoothConnectionWithin 1 A t (f x))
    {v : Z → V} (hv : P.SmoothSectionWithin 2 v t (f x)) :
    (P.pull f).laplacianWithin g (Connection.pullWithin f s A) (v ∘ f) s x =
      P.laplacianWithin g' A v t (f x) := by
  have hi' := hi.self_of_nhdsWithin hx
  exact (hi'.trace_map (hi'.isGram_of_target hg'.isGram)
    fun u => (Bundle.hessianWithin_pull hs hx ht hf hm hg' hi hP hA hv u u).symm).symm

theorem covariantDivergenceWithin_pull
    {α : Z → F →L[ℝ] ℝ} (hα : (tangentBundle Z).dual.SmoothSectionWithin 1 α t (f x)) :
    covariantDivergenceWithin g (Connection.pullWithin f s α) s x = covariantDivergenceWithin g' α t (f x) := by
  simpa only [Connection.pullWithin_zero, Bundle.pull_one] using
    Bundle.covariantDivergenceWithin_pull (A := 0) hs hx ht hf hm hg' hi Bundle.regularWithin_one hα

theorem laplacianWithin_pull
    {v : Z → ℝ} (hv : SmoothWithin 2 v t (f x)) :
    laplacianWithin g (v ∘ f) s x = laplacianWithin g' v t (f x) := by
  simpa only [Connection.pullWithin_zero, Bundle.pull_one] using
    Bundle.laplacianWithin_pull (A := 0) hs hx ht hf hm hg' hi Bundle.regularWithin_one
      (Bundle.smoothConnectionWithin_one_iff.mpr Bundle.smoothSectionWithin_zero) (Bundle.smoothSectionWithin_one.mpr hv)

theorem divergenceWithin_pull
    (hg : g.SmoothMetricWithin 1 s x)
    {Y : Z → F} (hY : (tangentBundle Z).SmoothSectionWithin 1 Y t (f x)) :
    divergenceWithin g (fun x => (diffWithin f s x).inverse (Y (f x))) s x =
      divergenceWithin g' Y t (f x) := by
  have hY' := ((hf.smoothSectionWithin_diffWithin (m := 1) (by decide) hx hs).clm_inverse
    (hi.self_of_nhdsWithin hx).isInvertible).clm_apply
      (hY.pull' (hf.of_le (by decide)) hm)
  simp only [Function.comp_apply] at hY'
  rw [← covariantDivergenceWithin_flat hs hx hg hY',
    ← covariantDivergenceWithin_flat ht (hm.self_of_nhdsWithin hx) hg' hY,
    ← covariantDivergenceWithin_pull hs hx ht hf hm hg' hi (hg'.smoothSectionWithin.clm_apply hY)]
  refine Bundle.covariantDivergenceWithin_congr hx .rfl rfl ?_
  filter_upwards [hi] with y hy
  ext u
  exact (hy.map_right (Y (f y)) u).symm

end Pull
end Yamabe.Manifolds

end

end

end OAI

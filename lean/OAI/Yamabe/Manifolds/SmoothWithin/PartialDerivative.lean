module

public import OAI.Yamabe.Manifolds.SpaceParameters
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import OAI.Yamabe.Manifolds.Parametric.HigherDerivatives

namespace OAI

/-!
# Taking partial derivatives in the right variable

If `f : X × E → F` is smooth within `s` and the slices `sₚ` for `p : X`
have unique derivatives, we can take `E` derivatives within `sₚ` and
the result will still be smooth. No chart regularity on `X` is assumed.

In particular this handles spatial derivatives in the presence of
parameters and is useful in building a manifold theory.
-/

open Set Filter
open scoped Topology

namespace Yamabe.Manifolds
open Space

variable {X E F G : Type*} [TopologicalSpace X] [Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n m : ℕ∞}
  {f : X × E → F} {s : Set (X × E)} {x : X × E}

omit [Space X] [NormedSpace ℝ E] in
private theorem tend_left (x : X × E) :
    Tendsto (Prod.mk x.1) (𝓝[Prod.mk x.1 ⁻¹' s] x.2) (𝓝[s] x) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (continuousAt_const.prodMk continuousAt_id |>.mono_left nhdsWithin_le_nhds)
    eventually_mem_nhdsWithin

private theorem fits_fderivWithin (hf : Fits n f s x) (hm : m + 1 ≤ n)
    (hs : ∀ p, UniqueDiffOn ℝ (Prod.mk p ⁻¹' s)) (hx : x ∈ s) :
    Fits m (fun y => fderivWithin ℝ (fun z => f (y.1, z))
      (Prod.mk y.1 ⁻¹' s) y.2) s x := by
  rw [fits_right_iff hx] at hf ⊢
  intro k hk
  obtain ⟨g, hg, he⟩ := hf (k + 1) (by
    push_cast; exact (add_le_add_left hk _).trans hm)
  let B := (ContinuousLinearMap.compL ℝ E (ambient X × E) F).flip
    (ContinuousLinearMap.inr ℝ (ambient X) E)
  have hd := hg.fderiv (k := k) (by simp)
  refine ⟨_, hd.post B.contDiff, ?_⟩
  have harg : ContinuousAt (fun y : X × E => (parameter y.1, (embedding x.1 y.1, y.2))) x :=
    (continuous_parameter.comp continuous_fst).continuousAt.prodMk <|
      ((continuousAt_embedding x.1).comp continuousAt_fst).prodMk continuousAt_snd
  filter_upwards [eventually_mem_nhdsWithin, harg.continuousWithinAt.eventually hg.eventually,
    eventually_eventually_nhdsWithin.mpr he] with y hy hgy he'
  have harg' : HasFDerivAt (fun z : E => (embedding x.1 y.1, z))
      (ContinuousLinearMap.inr ℝ (ambient X) E) y.2 :=
    (hasFDerivAt_const ..).prodMk (hasFDerivAt_id ..)
  have hxy := (hgy.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp y.2 harg'
  symm
  refine HasFDerivWithinAt.fderivWithin ?_ (hs y.1 y.2 hy)
  exact hxy.hasFDerivWithinAt.congr_of_eventuallyEq
    (((tend_left y).eventually he').mono fun _ h => h.symm) (he'.self_of_nhdsWithin hy).symm

public theorem SmoothWithin.fderivWithin_right (hf : SmoothWithin n f s x) (hm : m + 1 ≤ n)
    (hs : ∀ p, UniqueDiffOn ℝ (Prod.mk p ⁻¹' s)) (hx : x ∈ s) :
    SmoothWithin m (fun y => fderivWithin ℝ (fun z => f (y.1, z))
      (Prod.mk y.1 ⁻¹' s) y.2) s x := by
  constructor
  have ht := hf.test
  rw [insert_eq_of_mem hx] at ht ⊢
  filter_upwards [ht, eventually_mem_nhdsWithin] with _ hy hys
  exact fits_fderivWithin hy hm hs hys

public theorem SmoothAt.fderiv_right (hf : SmoothAt n f x) (hm : m + 1 ≤ n) :
    SmoothAt m (fun y => fderiv ℝ (fun z => f (y.1, z)) y.2) x := by
  simpa only [preimage_univ, fderivWithin_univ, SmoothAt] using
    SmoothWithin.fderivWithin_right (s := univ) hf hm (fun _ => uniqueDiffOn_univ) (mem_univ _)

public theorem SmoothWithin.isSymmSndFDerivWithinAt_right (hf : SmoothWithin n f s x) (hn : 2 ≤ n)
    (hs : UniqueDiffOn ℝ (Prod.mk x.1 ⁻¹' s)) (hx : x ∈ s) :
    IsSymmSndFDerivWithinAt ℝ (fun z => f (x.1, z)) (Prod.mk x.1 ⁻¹' s) x.2 := by
  rw [smoothWithin_right_iff, insert_eq_of_mem hx] at hf
  obtain ⟨g, hg, he⟩ := hf.self_of_nhdsWithin hx 2 hn
  let g₀ (z : E) := g (parameter x.1) (embedding x.1 x.1, z)
  have hcd : ContDiffAt ℝ 2 g₀ x.2 :=
    hg.contDiffAt.comp x.2 (contDiffAt_const.prodMk contDiffAt_id)
  have he' : g₀ =ᶠ[𝓝[Prod.mk x.1 ⁻¹' s] x.2] (fun z => f (x.1, z)) :=
    (tend_left x).eventually he
  have hx' : x.2 ∈ Prod.mk x.1 ⁻¹' s := hx
  rw [isSymmSndFDerivWithinAt_iff_iteratedFDerivWithin hs hx',
    ← he'.iteratedFDerivWithin_eq (he'.self_of_nhdsWithin hx'),
    iteratedFDerivWithin_eq_iteratedFDeriv hs hcd hx',
    ← isSymmSndFDerivAt_iff_iteratedFDeriv]
  exact hcd.isSymmSndFDerivAt (by simp)

private theorem post_iso (hf : SmoothWithin n f s x) (e : F ≃ₗᵢ[ℝ] G) (hm : m ≤ n) :
    SmoothWithin m (e ∘ f) s x := by
  rw [smoothWithin_into_norm_iff] at hf ⊢
  filter_upwards [hf] with y hy k hk
  obtain ⟨g, hg, he⟩ := hy k (hk.trans hm)
  exact ⟨_, hg.post e.contDiff, he.mono fun _ hz => congrArg e hz⟩

public theorem SmoothWithin.iteratedFDerivWithin_right {k : ℕ} (hf : SmoothWithin n f s x)
    (hm : m + k ≤ n)
    (hs : ∀ p, UniqueDiffOn ℝ (Prod.mk p ⁻¹' s)) (hx : x ∈ s) :
    SmoothWithin m (fun y => iteratedFDerivWithin ℝ k (fun z => f (y.1, z))
      (Prod.mk y.1 ⁻¹' s) y.2) s x := by
  induction k generalizing m with
  | zero =>
    simp_rw [iteratedFDerivWithin_zero_eq_comp]
    exact post_iso hf (continuousMultilinearCurryFin0 ℝ E F).symm (by simpa using hm)
  | succ k ih =>
    have hm' : m + 1 + k ≤ n := by
      rw [add_assoc, add_comm 1]; exact_mod_cast hm
    simp_rw [iteratedFDerivWithin_succ_eq_comp_left]
    exact post_iso (G := E [×(k + 1)]→L[ℝ] F)
      ((ih hm').fderivWithin_right (m := m) le_rfl hs hx)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E) F).symm le_rfl

public theorem SmoothAt.iteratedFDeriv_right {k : ℕ} (hf : SmoothAt n f x)
    (hm : m + k ≤ n) :
    SmoothAt m (fun y => iteratedFDeriv ℝ k (fun z => f (y.1, z)) y.2) x := by
  simpa only [preimage_univ, iteratedFDerivWithin_univ, SmoothAt] using
    SmoothWithin.iteratedFDerivWithin_right (s := univ) hf hm (fun _ => uniqueDiffOn_univ) (mem_univ _)

end Yamabe.Manifolds

end OAI

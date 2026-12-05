module

public import OAI.Yamabe.Manifolds.Riemannian.TensorAlgebra
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Riemannian.LeviCivita
import OAI.Yamabe.Manifolds.Bundle.ParallelCurvature
import OAI.Yamabe.Manifolds.BundleTangentRegularity
import OAI.Yamabe.Manifolds.Bundle.Curvature
import OAI.Yamabe.Manifolds.Bundle.TensorConnection
import OAI.Yamabe.Manifolds.Bundle.FormCurvature
import OAI.Yamabe.Manifolds.Bundle.AlternatingBundle
import OAI.Yamabe.Manifolds.Alternating.Basic
import OAI.Yamabe.Manifolds.Alternating.LowDegree
import OAI.Yamabe.Manifolds.Bundle.Bundle

namespace OAI

/-!
# Riemann tensor and scalar curvature
-/

public section

noncomputable section
namespace Yamabe.Manifolds

open Filter Set Topology
open scoped Yamabe.NormedInstances

set_option autoImplicit false
set_option maxSynthPendingDepth 8

variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type*} [TopologicalSpace Y] [Space Y]
  {F : Type*} [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : X} {s : Set X}
  {t : Set Y} {f : X → Y}

variable [FiniteDimensional ℝ E]

namespace Riemannian

variable [RegularModel X ⊤] {g g' : Riemannian X} {r : Set X}

lemma curvatureWithin_congr (hx : x ∈ s) (hst : s =ᶠ[𝓝 x] r)
    (he : g =ᶠ[𝓝[s] x] g') :
    g.curvatureWithin s x = g'.curvatureWithin r x := by
  have h : g.leviCivitaWithin s =ᶠ[𝓝[s] x] g'.leviCivitaWithin r := by
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_eventually_nhds.2 hst).filter_mono nhdsWithin_le_nhds,
      eventually_eventually_nhdsWithin.2 he] with y hy hst' he'
    exact leviCivitaWithin_congr hy hst' he'
  rw [curvatureWithin, curvatureWithin, Bundle.curvatureWithin_congr hx h, Bundle.curvatureWithin_congr_set hst]

lemma scalarWithin_congr (hx : x ∈ s) (hst : s =ᶠ[𝓝 x] r)
    (he : g =ᶠ[𝓝[s] x] g') :
    g.scalarWithin s x = g'.scalarWithin r x := by
  rw [scalarWithin, scalarWithin, ricciWithin, ricciWithin, curvatureWithin_congr hx hst he, he.eq_of_nhdsWithin hx]

lemma curvatureWithin_mono (hx : x ∈ r) (hr : UniqueDiffOnLeaves r) (hs : UniqueDiffOnLeaves s)
    (hrs : s ∈ 𝓝[r] x) (hg : g.SmoothMetricWithin 2 s x) :
    g.curvatureWithin r x = g.curvatureWithin s x := by
  have hx' : x ∈ s := mem_of_mem_nhdsWithin hx hrs
  have h : g.leviCivitaWithin r =ᶠ[𝓝[r] x] g.leviCivitaWithin s := by
    filter_upwards [eventually_mem_nhdsWithin,
      eventually_eventually_nhdsWithin.2 (show ∀ᶠ y in 𝓝[r] x, y ∈ s from hrs),
      hg.eventually_smoothMetricWithin.filter_mono (nhdsWithin_le_of_mem hrs)] with y hy hrs' hg'
    exact leviCivitaWithin_mono hy hr hs hrs' (hg'.of_le (by decide))
  rw [curvatureWithin, curvatureWithin, Bundle.curvatureWithin_congr hx h, Bundle.curvatureWithin_mono_of_mem_nhdsWithin
    hx hr hs hrs (regular_tangentBundle X).regularWithin (hg.smoothConnectionWithin_leviCivitaWithin 1 hx' hs)]

lemma scalarWithin_mono (hx : x ∈ r) (hr : UniqueDiffOnLeaves r) (hs : UniqueDiffOnLeaves s)
    (hrs : s ∈ 𝓝[r] x) (hg : g.SmoothMetricWithin 2 s x) :
    g.scalarWithin r x = g.scalarWithin s x := by
  rw [scalarWithin, scalarWithin, ricciWithin, ricciWithin, curvatureWithin_mono hx hr hs hrs hg]

lemma curvatureWithin_smul (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hg : g.SmoothMetricWithin 2 s x)
    {c : ℝ} (hc : 0 < c) :
    curvatureWithin (c • g) s x = g.curvatureWithin s x := by
  have h : leviCivitaWithin (c • g) s =ᶠ[𝓝[s] x] g.leviCivitaWithin s := by
    filter_upwards [hg.eventually_smoothMetricWithin, eventually_mem_nhdsWithin] with y hy hys
    exact leviCivitaWithin_smul hys hs (hy.of_le (by decide)) hc
  rw [curvatureWithin, curvatureWithin, Bundle.curvatureWithin_congr hx h]

lemma ricciWithin_smul (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hg : g.SmoothMetricWithin 2 s x)
    {c : ℝ} (hc : 0 < c) :
    ricciWithin (c • g) s x = g.ricciWithin s x := by
  ext u v
  rw [ricciWithin_apply, ricciWithin_apply, curvatureWithin_smul hx hs hg hc,
    Pi.smul_apply, hg.isGram.trace_scaled hc, smul_apply, map_smul,
    smul_inv_smul₀ hc.ne']

lemma scalarWithin_smul (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hg : g.SmoothMetricWithin 2 s x)
    {c : ℝ} (hc : 0 < c) :
    scalarWithin (c • g) s x = g.scalarWithin s x / c := by
  rw [scalarWithin, scalarWithin, ricciWithin_smul hx hs hg hc, Pi.smul_apply,
      hg.isGram.trace_scaled hc, smul_eq_mul, div_eq_inv_mul]

variable [RegularModel Y ⊤] [FiniteDimensional ℝ F]

lemma curvatureWithin_parallel {h : Riemannian Y}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (ht : UniqueDiffOnLeaves t)
    (hf : SmoothWithin 3 f s x) (hm : ∀ᶠ y in 𝓝[s] x, f y ∈ t)
    (hg : g.SmoothMetricWithin 2 s x) (hh : h.SmoothMetricWithin 2 t (f x))
    (hp : ∀ᶠ y in 𝓝[s] x, ((tangentBundle X).hom ((tangentBundle Y).pull f)).covariantDerivativeWithin
      ((g.leviCivitaWithin s).hom (Connection.pullWithin f s (h.leviCivitaWithin t))) (diffWithin f s) s y = 0)
    (u v w : E) :
    diffWithin f s x (g.curvatureWithin s x u v w) =
      h.curvatureWithin t (f x) (diffWithin f s x u)
        (diffWithin f s x v) (diffWithin f s x w) := by
  have hf₂ := hf.of_le (show 2 ≤ (3 : ℕ∞) by decide)
  have hh' := hh.smoothConnectionWithin_leviCivitaWithin 1 (hm.self_of_nhdsWithin hx) ht
  rw [curvatureWithin_apply, curvatureWithin_apply, ← Bundle.curvatureWithin_parallel hx hs
    (regular_tangentBundle X).regularWithin ((regular_tangentBundle Y).regularWithin.pull' hf₂ hm) (hg.smoothConnectionWithin_leviCivitaWithin 1 hx hs)
    (hh'.pullWithin' hx hs ht hf₂ hm (regular_tangentBundle Y).regularWithin)
    (hf.smoothSectionWithin_diffWithin le_rfl hx hs) hp,
    Bundle.curvatureWithin_pullWithin' hx hs ht hf₂ hm (regular_tangentBundle Y).regularWithin hh', pullFormWithin, Alternating.pull_apply]
  have e : (fun i => diffWithin f s x (![u,v] i)) =
      ![diffWithin f s x u, diffWithin f s x v] := by
    ext i; fin_cases i <;> rfl
  rw [e]

lemma curvatureWithin_pullWithin {h : Riemannian Y}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (ht : UniqueDiffOnLeaves t)
    (hf : SmoothWithin 3 f s x) (hm : ∀ᶠ y in 𝓝[s] x, f y ∈ t)
    (hi : (diffWithin f s x).IsInvertible)
    (hh : h.SmoothMetricWithin 2 t (f x)) (u v w : E) :
    diffWithin f s x ((h.pullWithin f s).curvatureWithin s x u v w) =
      h.curvatureWithin t (f x) (diffWithin f s x u)
        (diffWithin f s x v) (diffWithin f s x w) := by
  refine curvatureWithin_parallel hx hs ht hf hm (hh.pullWithin hx hs hf hm hi.injective) hh ?_ u v w
  have htend : Tendsto f (𝓝[s] x) (𝓝[t] (f x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hf.continuousWithinAt, hm⟩
  filter_upwards [eventually_mem_nhdsWithin, hf.eventually,
    eventually_eventually_nhdsWithin.2 hm,
    (hf.smoothSectionWithin_diffWithin (m := 2) le_rfl hx hs).eventually_isInvertible hi,
    htend.eventually hh.eventually_smoothMetricWithin] with y hy hf' hm' hi' hh'
  exact parallel_pullWithin hy hs ht (hf'.of_le (by decide)) hm' hi' (hh'.of_le (by decide))

lemma scalarWithin_pullWithin {h : Riemannian Y}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (ht : UniqueDiffOnLeaves t)
    (hf : SmoothWithin 3 f s x) (hm : ∀ᶠ y in 𝓝[s] x, f y ∈ t)
    (hi : (diffWithin f s x).IsInvertible)
    (hh : h.SmoothMetricWithin 2 t (f x)) :
    (h.pullWithin f s).scalarWithin s x = h.scalarWithin t (f x) := by
  obtain ⟨e,he⟩ := (hh.pullWithin hx hs hf hm hi.injective).isGram.exists_frame
  rw [scalarWithin_eq_sum he, scalarWithin_eq_sum (he.map (pullWithin_iso hi))]
  simp only [pullWithin_apply, curvatureWithin_pullWithin hx hs ht hf hm hi hh]

end Riemannian

namespace Bundle.SmoothFiberMetricWithin

variable [RegularModel X ⊤] {g : Riemannian X}

lemma curvatureWithin_skew (hg : g.SmoothMetricWithin 2 s x) (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (u v w z : E) :
    g x (g.curvatureWithin s x u v w) z = -g x w (g.curvatureWithin s x u v z) := by
  rw [Riemannian.curvatureWithin_apply, eq_neg_iff_add_eq_zero]
  refine curvatureWithin_metric hx hs (regular_tangentBundle X).regularWithin (hg.smoothConnectionWithin_leviCivitaWithin 1 hx hs) hg.smoothSectionWithin ?_ _ _ _
  filter_upwards [eventually_mem_nhdsWithin, hg.eventually_smoothMetricWithin] with y hy hg'
  exact (hg'.of_le (by decide)).leviCivitaWithin_metric hy hs

lemma curvatureWithin_cyclic (hg : g.SmoothMetricWithin 2 s x) (hx : x ∈ s)
    (hs : UniqueDiffOnLeaves s)
    (u v w : E) :
    g.curvatureWithin s x u v w + g.curvatureWithin s x v w u + g.curvatureWithin s x w u v = 0 := by
  -- d∇² on the identity-valued one-form. The first d∇ vanishes by zero torsion.
  have ha : ((tangentBundle X).forms 1).SmoothSectionWithin 2
      (fun _ => Alternating.of1 (ContinuousLinearMap.id ℝ E)) s x :=
    smoothSectionWithin_clm_id.alternatingTensors_of1
  have he : (tangentBundle X).covariantExteriorWithin (g.leviCivitaWithin s)
      (fun _ => Alternating.of1 (ContinuousLinearMap.id ℝ E)) s =ᶠ[𝓝[s] x] 0 := by
    filter_upwards [eventually_mem_nhdsWithin, hg.eventually_smoothMetricWithin] with y hy hg'
    ext a
    rw [show a = ![a 0, a 1] by ext i; fin_cases i <;> rfl, covariantExteriorWithin_of1_id]
    exact sub_eq_zero.mpr ((hg'.of_le (by decide)).leviCivitaWithin_symm hy hs _ _)
  have h := covariantExteriorWithin_covariantExteriorWithin hx hs (regular_tangentBundle X).regularWithin (hg.smoothConnectionWithin_leviCivitaWithin 1 hx hs) ha
  rw [covariantExteriorWithin_congr _ _ hx he, covariantExteriorWithin_zero, Alternating.castDegree_rfl] at h
  have hz := DFunLike.congr_fun h.symm ![u,v,w]
  rw [Alternating.wedge_two_one] at hz
  rw [g.curvatureWithin_swap s x w u, neg_apply, add_right_comm, ← sub_eq_add_neg,
      Riemannian.curvatureWithin_apply, Riemannian.curvatureWithin_apply, Riemannian.curvatureWithin_apply]
  exact hz

private lemma pair_exchange {I : Type*} (b : I → I → I → I → ℝ)
    (h : ∀ x y z w, b x y z w = -b y x z w)
    (g : ∀ x y z w, b x y z w = -b x y w z)
    (k : ∀ x y z w, b x y z w + b y z x w + b z x y w = 0)
    (x y z w : I) : b x y z w = b z w x y := by
  linarith [k x y z w, k x y w z, k x z w y, k y z w x,
    h z x y w, g x z y w,
    g x y w z, h y w x z, h w x y z,
    h w x z y, g x w z y,
    g y z w x, g z w y x, g w y z x]

lemma curvatureWithin_pair (hg : g.SmoothMetricWithin 2 s x) (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (u v w z : E) :
    g x (g.curvatureWithin s x u v w) z = g x (g.curvatureWithin s x w z u) v := by
  refine pair_exchange (fun a b c d => g x (g.curvatureWithin s x a b c) d) ?_ ?_ ?_ u v w z
  · intros
    rw [Riemannian.curvatureWithin_swap, neg_apply, map_neg, neg_apply]
  · intros
    rw [hg.curvatureWithin_skew hx hs, hg.isGram.symm]
  · intros
    rw [← add_apply, ← map_add, ← add_apply, ← map_add, hg.curvatureWithin_cyclic hx hs,
        map_zero, zero_apply]

lemma smoothSectionWithin_curvatureWithin (n : ℕ∞) (hg : g.SmoothMetricWithin (n+1+1) s x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) :
    ((tangentBundle X).hom ((tangentBundle X).hom ((tangentBundle X).hom (tangentBundle X)))).SmoothSectionWithin n (g.curvatureWithin s) s x := by
  have h := (hg.smoothConnectionWithin_leviCivitaWithin (n+1) hx hs).curvatureWithin n hx hs (regular_tangentBundle X).regularWithin
  rw [ad_gl] at h
  exact Riemannian.smoothSectionWithin_curvatureWithin_of_curvatureWithin (p := id) (g := fun _ => g) h

lemma smoothSectionWithin_ricciWithin (n : ℕ∞) (hg : g.SmoothMetricWithin (n+1+1) s x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) :
    (tangentBundle X).gram.SmoothSectionWithin n (g.ricciWithin s) s x :=
  Riemannian.smoothSectionWithin_ricciWithin_of_curvatureWithin (p := id) (g := fun _ => g)
    (hg.of_le (le_self_add.trans le_self_add)) (hg.smoothSectionWithin_curvatureWithin n hx hs)

lemma smoothWithin_scalarWithin (n : ℕ∞) (hg : g.SmoothMetricWithin (n+1+1) s x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) :
    SmoothWithin n (g.scalarWithin s) s x :=
  Riemannian.smoothWithin_scalarWithin_of_ricciWithin (p := id) (g := fun _ => g)
    (hg.of_le (le_self_add.trans le_self_add)) (hg.smoothSectionWithin_ricciWithin n hx hs)

end Bundle.SmoothFiberMetricWithin

section Unrestricted

variable [RegularModel X ⊤] {g g' : Riemannian X}

namespace Bundle.SmoothFiberMetricAt

lemma curvature_skew (hg : g.SmoothMetricAt 2 x) (u v w z : E) :
    g x (g.curvature x u v w) z = -g x w (g.curvature x u v z) :=
  hg.curvatureWithin_skew (mem_univ _) uniqueDiffOnLeaves_univ u v w z

lemma curvature_cyclic (hg : g.SmoothMetricAt 2 x) (u v w : E) :
    g.curvature x u v w + g.curvature x v w u + g.curvature x w u v = 0 :=
  hg.curvatureWithin_cyclic (mem_univ _) uniqueDiffOnLeaves_univ u v w

lemma curvature_pair (hg : g.SmoothMetricAt 2 x) (u v w z : E) :
    g x (g.curvature x u v w) z = g x (g.curvature x w z u) v :=
  hg.curvatureWithin_pair (mem_univ _) uniqueDiffOnLeaves_univ u v w z

lemma smoothSectionAt_curvature (n : ℕ∞) (hg : g.SmoothMetricAt (n+1+1) x) :
    ((tangentBundle X).hom ((tangentBundle X).hom ((tangentBundle X).hom (tangentBundle X)))).SmoothSectionAt n g.curvature x :=
  hg.smoothSectionWithin_curvatureWithin n (mem_univ _) uniqueDiffOnLeaves_univ

lemma smoothAt_scalar (n : ℕ∞) (hg : g.SmoothMetricAt (n+1+1) x) :
    SmoothAt n g.scalar x :=
  hg.smoothWithin_scalarWithin n (mem_univ _) uniqueDiffOnLeaves_univ

end Bundle.SmoothFiberMetricAt

lemma Bundle.SmoothFiberMetricOn.smoothOn_scalarWithin (n : ℕ∞)
    (hg : g.SmoothMetricOn (n+1+1) s) (hs : UniqueDiffOnLeaves s) :
    SmoothOn n (g.scalarWithin s) s :=
  fun y hy => (hg y hy).smoothWithin_scalarWithin n hy hs

lemma Bundle.SmoothFiberMetric.smooth_scalar (n : ℕ∞) (hg : g.SmoothMetric (n+1+1)) :
    Smooth n g.scalar :=
  fun y => (hg y).smoothAt_scalar n

namespace Riemannian

lemma curvatureWithin_of_mem (hs : s ∈ 𝓝 x) :
    g.curvatureWithin s x = g.curvature x :=
  curvatureWithin_congr (mem_of_mem_nhds hs) (eventuallyEqSet_univ.mpr hs) (.refl _ _)

lemma curvature_congr (he : g =ᶠ[𝓝 x] g') :
    g.curvature x = g'.curvature x :=
  curvatureWithin_congr (mem_univ _) (.refl _ _) (he.filter_mono nhdsWithin_le_nhds)

lemma scalarWithin_of_mem (hs : s ∈ 𝓝 x) :
    g.scalarWithin s x = g.scalar x :=
  scalarWithin_congr (mem_of_mem_nhds hs) (eventuallyEqSet_univ.mpr hs) (.refl _ _)

lemma scalar_congr (he : g =ᶠ[𝓝 x] g') :
    g.scalar x = g'.scalar x :=
  scalarWithin_congr (mem_univ _) (.refl _ _) (he.filter_mono nhdsWithin_le_nhds)

lemma scalar_smul (hg : g.SmoothMetricAt 2 x) {c : ℝ} (hc : 0 < c) :
    scalar (c • g) x = g.scalar x / c :=
  scalarWithin_smul (mem_univ _) uniqueDiffOnLeaves_univ hg hc

variable [RegularModel Y ⊤] [FiniteDimensional ℝ F] {h : Riemannian Y}

lemma curvature_pull (hf : SmoothAt 3 f x) (hi : (diff f x).IsInvertible)
    (hh : h.SmoothMetricAt 2 (f x)) (u v w : E) :
    diff f x ((h.pull f).curvature x u v w) =
      h.curvature (f x) (diff f x u) (diff f x v) (diff f x w) :=
  curvatureWithin_pullWithin (mem_univ _) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ hf
    (.of_forall fun _ => mem_univ _) hi hh u v w

lemma scalar_pull (hf : SmoothAt 3 f x) (hi : (diff f x).IsInvertible)
    (hh : h.SmoothMetricAt 2 (f x)) :
    (h.pull f).scalar x = h.scalar (f x) :=
  scalarWithin_pullWithin (mem_univ _) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ hf
    (.of_forall fun _ => mem_univ _) hi hh

end Riemannian
end Unrestricted

end Yamabe.Manifolds

end

end

end OAI

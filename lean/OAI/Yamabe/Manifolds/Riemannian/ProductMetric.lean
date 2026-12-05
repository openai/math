module

public import OAI.Yamabe.Manifolds.Riemannian.Christoffel
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Riemannian.LeviCivita
import OAI.Yamabe.Manifolds.Riemannian.ScalarCurvature
import OAI.Yamabe.Manifolds.BundleTangentRegularity
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.Bundle.CovariantDerivative

namespace OAI

/-!
# Product metrics

The projection differentials are parallel: their second fundamental forms
are symmetric, and skew when combined via product metric compatibility.
Hence they intertwine the curvature tensors.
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

namespace Riemannian

variable [RegularModel X ⊤] [RegularModel Y ⊤] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {g : Riemannian X} {h : Riemannian Y}
  {s : Set X} {t : Set Y} {x : X} {y : Y}

/-- Second fundamental form, i.e. covariant derivative of Df. -/
private abbrev secondFundamentalForm (g : Riemannian X) (h : Riemannian Y) (f : X → Y)
    (s : Set X) (t : Set Y) (x : X) :=
  ((tangentBundle X).hom ((tangentBundle Y).pull f)).covariantDerivativeWithin
    ((g.leviCivitaWithin s).hom (Connection.pullWithin f s (h.leviCivitaWithin t))) (diffWithin f s) s x

private lemma covDeriv_pullbackMetric {f : X → Y}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (ht : UniqueDiffOnLeaves t)
    (hf : SmoothWithin 2 f s x) (hm : ∀ᶠ z in 𝓝[s] x, f z ∈ t)
    (hg : g.SmoothMetricWithin 1 s x) (hh : h.SmoothMetricWithin 1 t (f x)) :
    (tangentBundle X).gram.SmoothSectionWithin 1 (h.pullWithin f s) s x ∧
    (∀ u v, secondFundamentalForm g h f s t x u v = secondFundamentalForm g h f s t x v u) ∧
    (∀ u v w, (tangentBundle X).gram.covariantDerivativeWithin (g.leviCivitaWithin s).gram (h.pullWithin f s) s x u v w =
      h (f x) (secondFundamentalForm g h f s t x u v) (diffWithin f s x w) +
      h (f x) (secondFundamentalForm g h f s t x u w) (diffWithin f s x v)) := by
  have hx' := hm.self_of_nhdsWithin hx
  have hf' := hf.of_le (show 1 ≤ (2 : ℕ∞) by decide)
  have hh' := hh.comp' hf' hm
  have hv := hf.smoothSectionWithin_diffWithin (m := 1) le_rfl hx hs
  refine ⟨hh'.smoothSectionWithin.gram_pull hv, ?_, ?_⟩
  · intro u v
    rw [secondFundamentalForm, ← sub_eq_zero, Bundle.covariantDerivativeWithin_diffWithin_asymm _ _ hx hs hf (hh.leviCivitaWithin_symm hx' ht),
      hg.leviCivitaWithin_symm hx hs, sub_self, map_zero]
  intro u v w
  have e := Bundle.covariantDerivativeWithin_gram_pull hx hs (tangentBundle_frame_self x) (tangentBundle_frame_self (f x)) hh'.smoothSectionWithin hv
    (g.leviCivitaWithin s) (Connection.pullWithin f s (h.leviCivitaWithin t)) u v w
  rw [Bundle.gram_parallel_pullWithin hx hs ht hf' hm hh.smoothSectionWithin (hh.leviCivitaWithin_metric hx' ht),
    zero_apply, zero_apply, zero_apply, zero_add, hh'.isGram.symm (diffWithin f s x v)] at e
  exact e

private lemma parallel_projs
    (hx : x ∈ s) (hy : y ∈ t) (hs : UniqueDiffOnLeaves s) (ht : UniqueDiffOnLeaves t)
    (hg : g.SmoothMetricWithin 1 s x) (hh : h.SmoothMetricWithin 1 t y) :
    secondFundamentalForm (g.cross h) g Prod.fst (s ×ˢ t) s (x,y) = 0 ∧
    secondFundamentalForm (g.cross h) h Prod.snd (s ×ˢ t) t (x,y) = 0 := by
  have hz : (x,y) ∈ s ×ˢ t := ⟨hx,hy⟩
  have hr := hs.prod ht
  have hc := hg.crossRiem hh
  have h₁ : ∀ᶠ z in 𝓝[s ×ˢ t] (x,y), z.1 ∈ s :=
    eventually_mem_nhdsWithin.mono (fun _ h => h.1)
  have h₂ : ∀ᶠ z in 𝓝[s ×ˢ t] (x,y), z.2 ∈ t :=
    eventually_mem_nhdsWithin.mono (fun _ h => h.2)
  obtain ⟨vg,sg,mg⟩ := covDeriv_pullbackMetric hz hr hs smoothWithin_fst h₁ hc hg
  obtain ⟨vh,sh,mh⟩ := covDeriv_pullbackMetric hz hr ht smoothWithin_snd h₂ hc hh

  -- Sum of pullback metrics is LC-parallel.
  have he : g.cross h =ᶠ[𝓝[s ×ˢ t] (x,y)]
      g.pullWithin Prod.fst (s ×ˢ t) + h.pullWithin Prod.snd (s ×ˢ t) := by
    filter_upwards [eventually_mem_nhdsWithin] with z hz
    refine DFunLike.ext _ _ fun _ => DFunLike.ext _ _ fun _ => ?_
    rw [cross_apply, Pi.add_apply, add_apply, add_apply, pullWithin_apply, pullWithin_apply,
        diffWithin_prod1 hz hr, diffWithin_prod2 hz hr]
    rfl
  have he' := hc.leviCivitaWithin_metric hz hr
  rw [Bundle.covariantDerivativeWithin_congr hz rfl he, Bundle.covariantDerivativeWithin_add hz hr vg vh] at he'

  -- Symmetry/skew argument for the pair of second fundamental forms.
  let J := secondFundamentalForm (g.cross h) g Prod.fst (s ×ˢ t) s (x,y)
  let K := secondFundamentalForm (g.cross h) h Prod.snd (s ×ˢ t) t (x,y)
  have hJK (u v w : E × F) : g.cross h (x,y) (J u v, K u v) w = 0 := by
    refine symm_skew (fun a b c => g.cross h (x,y) (J a b, K a b) c) ?_ ?_ u v w
    · intro a b c
      dsimp only [J,K]
      rw [sg, sh]
    intro a b c
    have e := DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun he' a) b) c
    rw [add_apply, add_apply, add_apply, mg, mh, diffWithin_prod1 hz hr, diffWithin_prod2 hz hr,
        add_add_add_comm] at e
    exact e
  have hj (u v : E × F) : (J u v, K u v) = 0 := by
    apply hc.isGram.ext_left
    intro w
    rw [hJK, map_zero, zero_apply]
  constructor
  · refine DFunLike.ext _ _ fun u => DFunLike.ext _ _ fun v => ?_
    exact congrArg Prod.fst (hj u v)
  · refine DFunLike.ext _ _ fun u => DFunLike.ext _ _ fun v => ?_
    exact congrArg Prod.snd (hj u v)

lemma curvatureWithin_cross
    (hx : x ∈ s) (hy : y ∈ t) (hs : UniqueDiffOnLeaves s) (ht : UniqueDiffOnLeaves t)
    (hg : g.SmoothMetricWithin 2 s x) (hh : h.SmoothMetricWithin 2 t y)
    (u v w : E × F) :
    (g.cross h).curvatureWithin (s ×ˢ t) (x,y) u v w =
      (g.curvatureWithin s x u.1 v.1 w.1, h.curvatureWithin t y u.2 v.2 w.2) := by
  have hz : (x,y) ∈ s ×ˢ t := ⟨hx,hy⟩
  have hr := hs.prod ht
  have h₁ : ∀ᶠ z in 𝓝[s ×ˢ t] (x,y), z.1 ∈ s :=
    eventually_mem_nhdsWithin.mono (fun _ h => h.1)
  have h₂ : ∀ᶠ z in 𝓝[s ×ˢ t] (x,y), z.2 ∈ t :=
    eventually_mem_nhdsWithin.mono (fun _ h => h.2)
  have hp : ∀ᶠ z in 𝓝[s ×ˢ t] (x,y),
      secondFundamentalForm (g.cross h) g Prod.fst (s ×ˢ t) s z = 0 ∧
      secondFundamentalForm (g.cross h) h Prod.snd (s ×ˢ t) t z = 0 := by
    have t₁ : Tendsto Prod.fst (𝓝[s ×ˢ t] (x,y)) (𝓝[s] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_fst.continuousWithinAt, h₁⟩
    have t₂ : Tendsto Prod.snd (𝓝[s ×ˢ t] (x,y)) (𝓝[t] y) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_snd.continuousWithinAt, h₂⟩
    filter_upwards [h₁,h₂,t₁.eventually hg.eventually_smoothMetricWithin,
      t₂.eventually hh.eventually_smoothMetricWithin] with z hz₁ hz₂ hg' hh'
    exact parallel_projs hz₁ hz₂ hs ht (hg'.of_le (by decide)) (hh'.of_le (by decide))
  have hc := hg.crossRiem hh
  apply Prod.ext
  · have e := curvatureWithin_parallel hz hr hs smoothWithin_fst h₁ hc hg
      (hp.mono fun _ h => h.1) u v w
    rw [diffWithin_prod1 hz hr] at e
    exact e
  · have e := curvatureWithin_parallel hz hr ht smoothWithin_snd h₂ hc hh
      (hp.mono fun _ h => h.2) u v w
    rw [diffWithin_prod2 hz hr] at e
    exact e

lemma scalarWithin_cross
    (hx : x ∈ s) (hy : y ∈ t) (hs : UniqueDiffOnLeaves s) (ht : UniqueDiffOnLeaves t)
    (hg : g.SmoothMetricWithin 2 s x) (hh : h.SmoothMetricWithin 2 t y) :
    (g.cross h).scalarWithin (s ×ˢ t) (x,y) =
      g.scalarWithin s x + h.scalarWithin t y := by
  obtain ⟨e,he⟩ := hg.isGram.exists_frame
  obtain ⟨f,hf⟩ := hh.isGram.exists_frame
  have he' : IsGramFrame (g.cross h (x,y))
      (Sum.elim (fun i => (e i, 0)) (fun j => (0, f j))) := by
    refine ⟨(hg.crossRiem hh).isGram, ?_⟩
    intro u
    rw [Fintype.sum_sum_type]
    apply Prod.ext <;> simp [cross_apply, Prod.fst_sum, Prod.snd_sum, he.sum_repr, hf.sum_repr]
  rw [scalarWithin_eq_sum he', scalarWithin_eq_sum he, scalarWithin_eq_sum hf]
  simp [Fintype.sum_sum_type, curvatureWithin_cross hx hy hs ht hg hh, cross_apply]

lemma scalar_cross (hg : g.SmoothMetricAt 2 x) (hh : h.SmoothMetricAt 2 y) :
    (g.cross h).scalar (x,y) = g.scalar x + h.scalar y := by
  have e := scalarWithin_cross (mem_univ _) (mem_univ _) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ hg hh
  rw [univ_prod_univ] at e
  exact e

end Riemannian

end Yamabe.Manifolds

end

end

end OAI

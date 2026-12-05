module

public import OAI.Yamabe.Manifolds.Riemannian.Compatibility
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.BundleTangentRegularity
import OAI.Yamabe.Manifolds.Bundle.TensorConnection
import OAI.Yamabe.Manifolds.Bundle.ConnectionTransport
import OAI.Yamabe.Manifolds.SmoothAt.SecondDifferential

namespace OAI

/-!
# The Levi-Civita connection

The pointwise formula in a centered frame gives torsion freeness and
metricity by algebra, as well as a *relative* formula comparing with
any torsionfree reference. The latter formula gives regularity without
direct calculations of Christoffel transformations. The local reference
can be made flat in any coordinate frame: this ensures zero torsion
because covariant differentiation of coordinate differentials detects
torsion (ordinary coordinate Hessian symmetry).

For naturality under a local metric isometry, we show the covariant
derivative of its differential is both symmetric and skew after using
opposite slots of the metric, hence zero.
-/

public section

noncomputable section
namespace Yamabe.Manifolds

open Filter Set Topology
open scoped Yamabe.NormedInstances

set_option autoImplicit false
-- We keep uniform base hypotheses in API lemmas.
set_option maxSynthPendingDepth 8

variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type*} [TopologicalSpace Y] [Space Y]
  {F : Type*} [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : X} {s : Set X}
  {t : Set Y} {f : X → Y}

namespace Riemannian

section Algebra

variable [FiniteDimensional ℝ E] {g : Gram E}

open ContinuousLinearMap in
lemma apply_christoffel (hg : IsGram g) (b : E →L[ℝ] Gram E) (u v w : E) :
    g (christoffel g b u v) w = 2⁻¹ * (b u v w + b v u w - b w u v) := by
  rw [christoffel, comp_apply, compL_apply, comp_apply, hg.apply_inverse]
  rfl

lemma christoffel_zero (hg : IsGram g) : christoffel g 0 = 0 := by
  ext u v
  apply hg.ext_left
  intro w
  simp [apply_christoffel hg]

variable {b : E →L[ℝ] Gram E}

lemma christoffel_symm (hg : IsGram g) (hb : ∀ u v w, b u v w = b u w v) (u v : E) :
    christoffel g b u v = christoffel g b v u := by
  apply hg.ext_left
  intro w
  rw [apply_christoffel hg, apply_christoffel hg, hb w u v, add_comm]

lemma christoffel_metric (hg : IsGram g) (hb : ∀ u v w, b u v w = b u w v) (u v w : E) :
    b u v w = g (christoffel g b u v) w + g v (christoffel g b u w) := by
  rw [hg.symm v, apply_christoffel hg, apply_christoffel hg, hb u w v]
  ring

private lemma christoffel_change (hg : IsGram g) (A : E →L[ℝ] E →L[ℝ] E)
    (ht : ∀ u v, A u v = A v u) (c : E →L[ℝ] Gram E)
    (hc : ∀ u v w, c u v w = b u v w - (g (A u v) w + g v (A u w))) :
    christoffel g b = A + christoffel g c := by
  ext u v
  apply hg.ext_left
  intro w
  rw [add_apply, add_apply, map_add, add_apply,
      apply_christoffel hg, apply_christoffel hg, hc, hc, hc,
      ht v u, ht w u, ht w v, hg.symm v (A u w)]
  ring

end Algebra

lemma leviCivitaWithin_eq_add [FiniteDimensional ℝ E] {g : Riemannian X} (hg : IsGram (g x))
    (A : VectorConnection X E) (ht : ∀ u v, A x u v = A x v u) :
    g.leviCivitaWithin s x =
      A x + christoffel (g x) ((tangentBundle X).gram.covariantDerivativeWithin A.gram g s x) := by
  rw [leviCivitaWithin]
  exact christoffel_change hg (A x) ht _ (Bundle.covariantDerivativeWithin_gram _ _ _ _ _)

end Riemannian

namespace Bundle

open ContinuousLinearMap in
lemma SmoothFiberMetricWithin.christoffel
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {P : VectorBundle X V} {g : X → Gram V} {b : X → V →L[ℝ] Gram V} {n : ℕ∞}
    (hg : P.SmoothFiberMetricWithin n g s x) (hb : (P.hom P.gram).SmoothSectionWithin n b s x) :
    (P.hom (P.hom P)).SmoothSectionWithin n (fun y => Riemannian.christoffel (g y) (b y)) s x := by
  have ht : (P.gram.hom P.gram).SmoothSectionWithin n (fun _ =>
      (flipₗᵢ ℝ V V ℝ).toContinuousLinearEquiv.toContinuousLinearMap) s x :=
    smoothSectionWithin_intertwiner (by intros; ext; rfl)
  have hm := ((hb.add hb.clm_flip).sub (ht.clm_comp hb.clm_flip)).const_smul ((2 : ℝ)⁻¹)
  have hu := ((smoothSection_compL P P.dual P).smoothSectionWithin.clm_apply hg.sharp).clm_comp hm
  unfold Riemannian.christoffel
  exact hu

end Bundle

section Core

variable [RegularModel X ⊤] [FiniteDimensional ℝ E] {g : Riemannian X}

namespace Bundle.SmoothFiberMetricWithin

omit [FiniteDimensional ℝ E] in
private lemma zero_covariantDerivativeWithin_symm (hg : g.SmoothMetricWithin 1 s x) (hx : x ∈ s)
    (hs : UniqueDiffOnLeaves s)
    (u v w : E) :
    (tangentBundle X).gram.covariantDerivativeWithin 0 g s x u v w = (tangentBundle X).gram.covariantDerivativeWithin 0 g s x u w v := by
  simpa only [VectorConnection.gram_zero] using Bundle.covariantDerivativeWithin_gram_symm hx hs (tangentBundle_frame_self x) hg 0 u v w

/-- Torsion-freeness, expressed in centered coordinate frames. -/
lemma leviCivitaWithin_symm (hg : g.SmoothMetricWithin 1 s x) (hx : x ∈ s)
    (hs : UniqueDiffOnLeaves s) (u v : E) :
    g.leviCivitaWithin s x u v = g.leviCivitaWithin s x v u := by
  rw [Riemannian.leviCivitaWithin]
  exact Riemannian.christoffel_symm hg.isGram (zero_covariantDerivativeWithin_symm hg hx hs) u v

lemma leviCivitaWithin_metric (hg : g.SmoothMetricWithin 1 s x) (hx : x ∈ s)
    (hs : UniqueDiffOnLeaves s) :
    (tangentBundle X).gram.covariantDerivativeWithin (g.leviCivitaWithin s).gram g s x = 0 := by
  ext u v w
  rw [Bundle.covariantDerivativeWithin_gram]
  have b := Riemannian.christoffel_metric hg.isGram (zero_covariantDerivativeWithin_symm hg hx hs) u v w
  rw [Riemannian.leviCivitaWithin]
  exact sub_eq_zero.mpr b

omit [RegularModel X ⊤] in
lemma leviCivitaWithin_eq (hg : g.SmoothMetricWithin 1 s x) (_hx : x ∈ s) (_hs : UniqueDiffOnLeaves s)
    {A : VectorConnection X E}
    (hm : (tangentBundle X).gram.covariantDerivativeWithin A.gram g s x = 0)
    (ht : ∀ u v, A x u v = A x v u) :
    g.leviCivitaWithin s x = A x := by
  rw [Riemannian.leviCivitaWithin_eq_add hg.isGram A ht, hm, Riemannian.christoffel_zero hg.isGram, add_zero]

omit [RegularModel X ⊤] in
lemma leviCivitaWithin_eq_add (hg : g.SmoothMetricWithin 1 s x) (_hx : x ∈ s)
    (_hs : UniqueDiffOnLeaves s)
    (A : VectorConnection X E) (ht : ∀ u v, A x u v = A x v u) :
    g.leviCivitaWithin s x =
      A x + Riemannian.christoffel (g x) ((tangentBundle X).gram.covariantDerivativeWithin A.gram g s x) :=
  Riemannian.leviCivitaWithin_eq_add hg.isGram A ht

lemma diffWithin_pairing (hg : g.SmoothMetricWithin 1 s x) (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    {v w : X → E}
    (hv : (tangentBundle X).SmoothSectionWithin 1 v s x) (hw : (tangentBundle X).SmoothSectionWithin 1 w s x) (z : E) :
    diffWithin (fun y => g y (v y) (w y)) s x z =
      g x ((tangentBundle X).covariantDerivativeWithin (g.leviCivitaWithin s) v s x z) (w x) +
      g x (v x) ((tangentBundle X).covariantDerivativeWithin (g.leviCivitaWithin s) w s x z) := by
  rw [Bundle.diffWithin_pairing hx hs (tangentBundle_frame_self x) hg.smoothSectionWithin hv hw (g.leviCivitaWithin s), hg.leviCivitaWithin_metric hx hs]
  simp

end Bundle.SmoothFiberMetricWithin
end Core

section Normed

variable [FiniteDimensional ℝ E] {g : Riemannian E} {s : Set E} {x : E}

omit [FiniteDimensional ℝ E] in
private lemma covariantDerivativeWithin_normed :
    (tangentBundle E).gram.covariantDerivativeWithin 0 g s x = diffWithin g s x := by
  rw [tangentBundle_self, Bundle.gram, Bundle.hom_one_one, Bundle.hom_one_one, Bundle.one_covariantDerivativeWithin_zero_conn]

omit [FiniteDimensional ℝ E] in
lemma Riemannian.leviCivitaWithin_normed (_hx : x ∈ s) :
    g.leviCivitaWithin s x = christoffel (g x) (diffWithin g s x) := by
  rw [leviCivitaWithin, covariantDerivativeWithin_normed]

lemma Bundle.SmoothFiberMetricWithin.diffWithin_metric (hg : g.SmoothMetricWithin 1 s x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (u v w : E) :
    diffWithin g s x u v w =
      g x (g.leviCivitaWithin s x u v) w + g x v (g.leviCivitaWithin s x u w) := by
  have h := covariantDerivativeWithin_gram (tangentBundle E) (g.leviCivitaWithin s) g s x u v w
  rw [hg.leviCivitaWithin_metric hx hs, covariantDerivativeWithin_normed] at h
  exact sub_eq_zero.mp h.symm

omit [FiniteDimensional ℝ E] in
lemma Riemannian.leviCivita_normed : g.leviCivita x = christoffel (g x) (diff g x) :=
  leviCivitaWithin_normed (mem_univ _)

lemma Bundle.SmoothFiberMetricAt.diff_metric (hg : g.SmoothMetricAt 1 x) (u v w : E) :
    diff g x u v w = g x (g.leviCivita x u v) w + g x v (g.leviCivita x u w) :=
  SmoothFiberMetricWithin.diffWithin_metric hg (mem_univ _) uniqueDiffOnLeaves_univ u v w

end Normed

section Hessian

variable [RegularModel X ⊤] [RegularModel Y ⊤]

lemma Bundle.covariantDerivativeWithin_diffWithin_asymm (A : VectorConnection X E)
    (B : VectorConnection Y F)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 2 f s x)
    (hB : ∀ u v, B (f x) u v = B (f x) v u) (u v : E) :
    let H := ((tangentBundle X).hom ((tangentBundle Y).pull f)).covariantDerivativeWithin
      (A.hom (Connection.pullWithin f s B)) (diffWithin f s) s x
    H u v - H v u = diffWithin f s x (A x v u - A x u v) := by
  have h : diffWithin (fun y =>
        (((tangentBundle X).hom ((tangentBundle Y).pull f)).frame x y).symm (diffWithin f s y)) s x u v =
      diffWithin (fun y =>
        (((tangentBundle X).hom ((tangentBundle Y).pull f)).frame x y).symm (diffWithin f s y)) s x v u :=
    hf.isSymmDiffWithin hx hs u v
  simp only [covariantDerivativeWithin, add_apply, ContinuousLinearMap.flip_apply, VectorConnection.hom_apply,
    sub_apply, Connection.pullWithin, ContinuousLinearMap.comp_apply]
  rw [h, hB, map_sub]
  abel

end Hessian

lemma Riemannian.exists_symmetric_ref [RegularModel X ⊤] [CompleteSpace E] (x : X) :
    ∃ A : VectorConnection X E, (tangentBundle X).SmoothConnectionAt ⊤ A x ∧
      ∀ᶠ y in 𝓝 x, ∀ u v, A y u v = A y v u := by
  let e := (tangentBundle X).frame x
  let A : VectorConnection X E := (1 : VectorBundle X E).gauge (tangentBundle X) e 0
  refine ⟨A, ?_, ?_⟩
  · have h0 : (1 : VectorBundle X E).SmoothConnectionWithin ⊤ 0 univ x := Bundle.smoothConnectionWithin_one_iff.mpr Bundle.smoothSectionWithin_zero
    exact h0.gaugeWithin (mem_univ x) uniqueDiffOnLeaves_univ Bundle.regularWithin_one (regular_tangentBundle X).regularWithin Bundle.smoothFrameWithin_frame.smoothBundleMapWithin
  filter_upwards [chartSource_mem x] with y hy
  have he : (1 : VectorBundle X E).SmoothBundleMapWithin (tangentBundle X) 1 e univ y := Bundle.SmoothFrameWithin.smoothBundleMapWithin (smoothFrameAt_tangentBundle_frame hy)
  have hi : (tangentBundle X).gaugeWithin 1 e⁻¹ A univ y = 0 :=
    Bundle.gaugeWithin_inv_gaugeWithin (mem_univ y) uniqueDiffOnLeaves_univ Bundle.regularWithin_one
      (regular_tangentBundle X).regularWithin he 0
  rw [← Bundle.transportWithin_eq_gaugeWithin (mem_univ y) uniqueDiffOnLeaves_univ (tangentBundle_frame_self y)
    (Q := 1) rfl (show (tangentBundle X).SmoothBundleMapWithin 1 1 e⁻¹ univ y from he.inv)] at hi
  -- The coframe is parallel.
  have hall : ((tangentBundle X).hom ((tangentBundle E).pull (coord x))).covariantDerivativeWithin
      (A.hom (Connection.pullWithin (coord x) univ (0 : VectorConnection E E)))
      (diffWithin (coord x) univ) univ y = 0 := by
    have hp : Connection.pullWithin (coord x) univ (0 : VectorConnection E E) = 0 := by
      funext z; ext; rfl
    rw [tangentBundle_self, Bundle.pull_one, hp]
    have hl : ((tangentBundle X).hom (1 : VectorBundle X E)).covariantDerivativeWithin (A.hom 0)
        (fun z => (e⁻¹ z).toContinuousLinearMap) univ y = 0 :=
      Bundle.transportWithin_eq_iff.mp hi
    refine Eq.trans ?_ hl
    refine Bundle.covariantDerivativeWithin_congr (mem_univ _) rfl ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((RegularModel.isOpen 1 x).mem_nhds hy)] with z hz
    exact (coe_tangentBundle_frame_symm hz).symm
  intro u v
  have h := (Bundle.covariantDerivativeWithin_diffWithin_asymm A (0 : VectorConnection E E)
    (mem_univ y) uniqueDiffOnLeaves_univ (smoothAt_coord hy) (fun _ _ => rfl) v u)
  dsimp only at h
  rw [hall, map_sub, zero_apply, zero_apply, zero_apply, zero_apply, sub_self] at h
  exact (coordDiff x hy).injective (sub_eq_zero.mp h.symm)

section More

variable [RegularModel X ⊤] [FiniteDimensional ℝ E] {g g' : Riemannian X} {r : Set X}

omit [FiniteDimensional ℝ E] in
lemma Riemannian.leviCivitaWithin_congr (hx : x ∈ s) (hst : s =ᶠ[𝓝 x] r)
    (he : g =ᶠ[𝓝[s] x] g') :
    g.leviCivitaWithin s x = g'.leviCivitaWithin r x := by
  rw [leviCivitaWithin, leviCivitaWithin, he.eq_of_nhdsWithin hx, Bundle.covariantDerivativeWithin_congr hx rfl he, Bundle.covariantDerivativeWithin_congr_set hst]

omit [FiniteDimensional ℝ E] in
lemma Riemannian.leviCivitaWithin_mono (hx : x ∈ r) (hr : UniqueDiffOnLeaves r)
    (hs : UniqueDiffOnLeaves s)
    (hrs : s ∈ 𝓝[r] x) (hg : g.SmoothMetricWithin 1 s x) :
    g.leviCivitaWithin r x = g.leviCivitaWithin s x := by
  rw [leviCivitaWithin, leviCivitaWithin, Bundle.covariantDerivativeWithin_mono_of_mem_nhdsWithin hg.smoothSectionWithin hx hr hs hrs]

lemma Riemannian.leviCivitaWithin_smul (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hg : g.SmoothMetricWithin 1 s x)
    {c : ℝ} (hc : 0 < c) :
    Riemannian.leviCivitaWithin (c • g) s x = g.leviCivitaWithin s x := by
  have hg' : Riemannian.SmoothMetricWithin 1 (c • g) s x := hg.smul smoothWithin_const hc
  refine hg'.leviCivitaWithin_eq hx hs ?_ (hg.leviCivitaWithin_symm hx hs)
  rw [Bundle.covariantDerivativeWithin_const_smul hx hs, hg.leviCivitaWithin_metric hx hs, smul_zero]

variable [RegularModel Y ⊤] [FiniteDimensional ℝ F]

lemma Riemannian.parallel_pullWithin {h : Riemannian Y}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (ht : UniqueDiffOnLeaves t)
    (hf : SmoothWithin 2 f s x) (hm : ∀ᶠ y in 𝓝[s] x, f y ∈ t)
    (hi : (diffWithin f s x).IsInvertible)
    (hh : h.SmoothMetricWithin 1 t (f x)) :
    ((tangentBundle X).hom ((tangentBundle Y).pull f)).covariantDerivativeWithin
      (((h.pullWithin f s).leviCivitaWithin s).hom (Connection.pullWithin f s (h.leviCivitaWithin t)))
      (diffWithin f s) s x = 0 := by
  have hx' := hm.self_of_nhdsWithin hx
  have hf₁ := hf.of_le (show 1 ≤ (2 : ℕ∞) by decide)
  have hg := hh.pullWithin hx hs hf hm hi.injective
  refine Bundle.parallel_of_symm hx hs (tangentBundle_frame_self x) (tangentBundle_frame_self (f x))
    (hh.comp' hf₁ hm) (hf.smoothSectionWithin_diffWithin (m := 1) le_rfl hx hs) hi
    (hg.leviCivitaWithin_metric hx hs)
    (Bundle.gram_parallel_pullWithin hx hs ht hf₁ hm hh.smoothSectionWithin (hh.leviCivitaWithin_metric hx' ht)) ?_
  intro u v
  rw [← sub_eq_zero, Bundle.covariantDerivativeWithin_diffWithin_asymm _ _ hx hs hf (hh.leviCivitaWithin_symm hx' ht),
    hg.leviCivitaWithin_symm hx hs, sub_self, map_zero]

lemma Bundle.SmoothFiberMetricWithin.smoothConnectionWithin_leviCivitaWithin (n : ℕ∞)
    (hg : g.SmoothMetricWithin (n+1) s x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) :
    (tangentBundle X).SmoothConnectionWithin n (g.leviCivitaWithin s) s x := by
  obtain ⟨A,hA,hsymm⟩ := Riemannian.exists_symmetric_ref x
  have ha : (tangentBundle X).SmoothConnectionWithin n A s x := (hA.smoothConnectionWithin hx hs (regular_tangentBundle X x)).of_le le_top
  have hgram : (tangentBundle X).gram.RegularWithin (n+1) s x :=
    (regular_tangentBundle X).regularWithin.hom ((regular_tangentBundle X).regularWithin.hom regularWithin_one)
  have hb := (ha.gram hx hs (regular_tangentBundle X).regularWithin).covariantDerivativeWithin hx hs hgram hg.smoothSectionWithin
  apply ha.of_sub
  rw [ad_gl]
  have h := (hg.of_le le_self_add).christoffel hb
  refine h.congr_of_eventuallyEq_of_mem ?_ hx
  filter_upwards [hsymm.filter_mono nhdsWithin_le_nhds, hg.eventually_isGram] with y hy hgy
  exact sub_eq_of_eq_add' (Riemannian.leviCivitaWithin_eq_add hgy A hy)

namespace Bundle

lemma SmoothFiberMetricAt.leviCivita_metric (hg : g.SmoothMetricAt 1 x) :
    (tangentBundle X).gram.covariantDerivative g.leviCivita.gram g x = 0 :=
  SmoothFiberMetricWithin.leviCivitaWithin_metric hg (mem_univ _) uniqueDiffOnLeaves_univ

lemma SmoothFiberMetricAt.leviCivita_symm (hg : g.SmoothMetricAt 1 x) (u v : E) :
    g.leviCivita x u v = g.leviCivita x v u :=
  SmoothFiberMetricWithin.leviCivitaWithin_symm hg (mem_univ _) uniqueDiffOnLeaves_univ u v

lemma SmoothFiberMetricAt.diff_pairing (hg : g.SmoothMetricAt 1 x)
    {v w : X → E}
    (hv : (tangentBundle X).SmoothSectionAt 1 v x) (hw : (tangentBundle X).SmoothSectionAt 1 w x) (z : E) :
    diff (fun y => g y (v y) (w y)) x z =
      g x ((tangentBundle X).covariantDerivative g.leviCivita v x z) (w x) +
      g x (v x) ((tangentBundle X).covariantDerivative g.leviCivita w x z) :=
  SmoothFiberMetricWithin.diffWithin_pairing hg (mem_univ _) uniqueDiffOnLeaves_univ hv hw z

lemma SmoothFiberMetricAt.smoothConnectionAt_leviCivita (n : ℕ∞) (hg : g.SmoothMetricAt (n+1) x) :
    (tangentBundle X).SmoothConnectionAt n g.leviCivita x :=
  SmoothFiberMetricWithin.smoothConnectionWithin_leviCivitaWithin n hg (mem_univ _) uniqueDiffOnLeaves_univ

lemma SmoothFiberMetricOn.smoothConnectionOn_leviCivitaWithin (n : ℕ∞)
    (hg : g.SmoothMetricOn (n+1) s) (hs : UniqueDiffOnLeaves s) :
    (tangentBundle X).SmoothConnectionOn n (g.leviCivitaWithin s) s :=
  fun x hx => (hg x hx).smoothConnectionWithin_leviCivitaWithin n hx hs

lemma SmoothFiberMetric.smoothConnection_leviCivita (n : ℕ∞) (hg : g.SmoothMetric (n+1)) :
    (tangentBundle X).SmoothConnection n g.leviCivita :=
  fun x => (hg x).smoothConnectionAt_leviCivita n

end Bundle

omit [FiniteDimensional ℝ E] in
lemma Riemannian.leviCivitaWithin_of_mem (hs : s ∈ 𝓝 x) :
    g.leviCivitaWithin s x = g.leviCivita x :=
  leviCivitaWithin_congr (mem_of_mem_nhds hs) (eventuallyEqSet_univ.mpr hs) (.refl _ _)

omit [FiniteDimensional ℝ E] in
lemma Riemannian.leviCivita_congr (he : g =ᶠ[𝓝 x] g') :
    g.leviCivita x = g'.leviCivita x :=
  leviCivitaWithin_congr (mem_univ _) (.refl _ _) (he.filter_mono nhdsWithin_le_nhds)

lemma Riemannian.leviCivita_smul (hg : g.SmoothMetricAt 1 x)
    {c : ℝ} (hc : 0 < c) :
    Riemannian.leviCivita (c • g) x = g.leviCivita x :=
  leviCivitaWithin_smul (mem_univ _) uniqueDiffOnLeaves_univ hg hc

lemma Riemannian.parallel_pull {h : Riemannian Y}
    (hf : SmoothAt 2 f x)
    (hi : (diff f x).IsInvertible)
    (hh : h.SmoothMetricAt 1 (f x)) :
    ((tangentBundle X).hom ((tangentBundle Y).pull f)).covariantDerivative
      ((h.pull f).leviCivita.hom (Connection.pull f h.leviCivita)) (diff f) x = 0 :=
  parallel_pullWithin (mem_univ _) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ hf (.of_forall fun _ => mem_univ _) hi hh

end More

end Yamabe.Manifolds

end

end

end OAI

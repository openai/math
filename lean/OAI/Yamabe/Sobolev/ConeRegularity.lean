module

public import OAI.Yamabe.Manifolds.Boundary
public import OAI.Yamabe.Manifolds.BundleTangent
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.AtlasLocalCharts
import OAI.Yamabe.Manifolds.SmoothWithin.PartialDerivative
public import OAI.Yamabe.Sobolev.Domain
public import OAI.Yamabe.Manifolds.Bundle.MixedSections
import OAI.Yamabe.Manifolds.TorusBasic
import OAI.Yamabe.Sobolev.MixedBasic
import OAI.Yamabe.Sobolev.SobolevEmbedding
import OAI.Yamabe.Sobolev.LocalModes
import OAI.Yamabe.Sobolev.ConeOperator
import OAI.Yamabe.Sobolev.MixedTrace
import OAI.Yamabe.Manifolds.FiniteProducts

namespace OAI

noncomputable section
namespace Yamabe.Sobolev.Cone

open Manifolds Filter Set Topology

variable {X D : Type*} [TopologicalSpace X] [Space X] [Model X D]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [RegularModel X ⊤]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {t : X → A} {j : A → X} {S : Set A} {x : X}

private lemma d_left (h : LocalInverseWithin 1 t j univ S x) (v : D) :
    diffWithin j S (t x) (diff t x v) = v := by
  have hc := diffWithin_comp' h.mem uniqueDiffOnLeaves_univ h.inv_smoothWithin h.smoothWithin h.maps
  rw [Function.comp_def, diffWithin_congr (g := id) h.mem h.left, diffWithin_id h.mem uniqueDiffOnLeaves_univ] at hc
  exact DFunLike.congr_fun hc.symm v

private lemma d_right (h : LocalInverseWithin 1 t j univ S x) (hs : UniqueDiffOnLeaves S) (v : A) :
    diff t x (diffWithin j S (t x) v) = v := by
  have hc := diffWithin_comp' h.symm.mem hs h.symm.inv_smoothWithin h.symm.smoothWithin h.symm.maps
  rw [Function.comp_def, diffWithin_congr (g := id) h.maps_mem h.right,
    diffWithin_id h.maps_mem hs, h.eq] at hc
  exact DFunLike.congr_fun hc.symm v

private lemma gradient {z : A} {f : A → D} (hf : SmoothWithin ⊤ f S z)
    (hs : UniqueDiffOnLeaves S) (hz : z ∈ S) : SmoothWithin ⊤ (diffWithin f S) S z := by
  have h : SmoothWithin ⊤ (f ∘ Prod.snd) (Prod.snd ⁻¹' S) ((0:ℝ), z) :=
    hf.comp smoothWithin_snd (fun _ => id)
  rw [funext (diffWithin_selfModel f S)]
  exact (h.fderivWithin_right le_top (fun _ => uniqueDiffOnLeaves_selfModel.mp hs) hz).comp
    ((smoothWithin_const (y := (0:ℝ))).prodMk smoothWithin_id) (fun _ => id)

private lemma tb_cancel (x y : X) (hy : y ∈ chartSource x) (v : D) :
    (tangentBundle X).frame x y (diff (coord x) y v) = v := by
  have h : (diff (coord x) y).IsInvertible := ⟨coordDiff x hy, rfl⟩
  simp only [tangentBundle, dite_eq_left h]
  rw [← DFunLike.congr_fun h.choose_spec v]
  exact h.choose.symm_apply_apply v

private lemma frame (h : LocalInverseWithin ⊤ t j univ S x) (hs : UniqueDiffOnLeaves S) :
    ∃ c : X → A →L[ℝ] D, SmoothAt ⊤ c x ∧
      ∀ᶠ y in 𝓝 x, ∀ v, diff t y ((tangentBundle X).frame x y (c y v)) = v := by
  have hg : SmoothWithin ⊤ (coord x ∘ j) S (t x) :=
    SmoothWithin.comp_of_eq (smoothAt_coord_self x) h.inv_smoothWithin (mapsTo_univ ..) h.eq
  refine ⟨_, (gradient hg hs h.maps_mem).comp' h.smoothWithin h.maps, ?_⟩
  have he := (h.of_le (m := 1) le_top).eventually
  rw [nhdsWithin_univ] at he
  filter_upwards [he, chartSource_mem x] with y hy hxy
  intro v
  have hm : j (t y) ∈ chartSource x := hy.eq.symm ▸ hxy
  rw [Function.comp_apply, diffWithin_comp_smoothAt hy.maps_mem hs (smoothAt_coord hm) hy.inv_smoothWithin,
    hy.eq, ContinuousLinearMap.comp_apply, tb_cancel _ _ hxy]
  exact d_right hy hs v

private lemma ud_halfspace (L : A →L[ℝ] ℝ) : UniqueDiffOnLeaves {y | 0 ≤ L y} := by
  refine uniqueDiffOnLeaves_selfModel.mpr (uniqueDiffOn_convex (convex_halfSpace_ge L.isLinear 0) ?_)
  by_cases h : ∃ y, 0 < L y
  · obtain ⟨y, hy⟩ := h
    exact ⟨y, mem_interior_iff_mem_nhds.mpr (L.continuous.continuousAt (le_mem_nhds hy))⟩
  · push Not at h
    exact ⟨0, mem_interior_iff_mem_nhds.mpr
      (Eventually.of_forall fun y => show 0 ≤ L y from by simpa using h (-y))⟩

public lemma chart [HasBoundaryCharts X ⊤] (e : D ≃L[ℝ] A) (x : X) :
    ∃ (t : X → A) (L : A →L[ℝ] ℝ),
      SmoothAt ⊤ t x ∧ Function.Bijective (diff t x) ∧
      map t (𝓝 x) = 𝓝[{y | 0 ≤ L y}] (t x) ∧
      ∃ c : X → A →L[ℝ] D, SmoothAt ⊤ c x ∧
        ∀ᶠ y in 𝓝 x, ∀ v, diff t y ((tangentBundle X).frame x y (c y v)) = v := by
  obtain ⟨t, j, L, h⟩ := HasBoundaryCharts.chart (n := ⊤) x
  let L' := L.comp e.symm.toContinuousLinearMap
  have he : LocalInverseWithin ⊤ e e.symm {y | 0 ≤ L y} {y | 0 ≤ L' y} (t x) := by
    refine ⟨h.maps_mem, (Smooth.of_contDiff e.contDiff).smoothWithin, (Smooth.of_contDiff e.symm.contDiff).smoothWithin,
      eventually_mem_nhdsWithin.mono (fun y hy => ?_), eventually_mem_nhdsWithin,
      Eventually.of_forall e.symm_apply_apply, Eventually.of_forall e.apply_symm_apply⟩
    simpa [L'] using hy
  have g := he.comp h
  have hs := ud_halfspace L'
  have g₁ := g.of_le (m := 1) le_top
  exact ⟨_, _, g.smoothWithin, ⟨Function.LeftInverse.injective (d_left g₁),
    Function.RightInverse.surjective (d_right g₁ hs)⟩,
    by simpa using g.map_nhds_eq, frame g hs⟩

end Yamabe.Sobolev.Cone

end
end OAI

namespace OAI

noncomputable section
namespace Yamabe.Sobolev

open Manifolds

sobModels X D

variable {P E : Type} [TopologicalSpace P] [Space P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {x : X} {f : P → X → E} {m : ℕ} [HighOrder m] {n : ℕ∞}
  {s : Set P} {p : P}

namespace Cone
open Filter Set Topology

variable {ι : Type} [Fintype ι]
  {t : X → (ι → ℝ)} {B : X → (ι → ℝ) →L[ℝ] D}

omit [FiniteDimensional ℝ D] [DimensionLEFour D] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [HighOrder m] in
private lemma compat
    (hs : (Fintype.card ι : ℝ) / 2 + 1 < m)
    (ht : SmoothAt 1 t x) {R : (ι → ℝ) →L[ℝ] D} (hR : ∀ v, diff t x (R v) = v)
    {u : Modes ι E m} {g : X → E}
    (hu : (u.eval ∘ torusQuotient) ∘ t =ᶠ[𝓝 x] g) :
    HasFDerivAt (u.eval ∘ torusQuotient) ((diff g x).comp R) (t x) := by
  have hc : ContDiff ℝ 1 (u.eval ∘ torusQuotient) := by
    simpa using u.contDiff_eval (k := 1) (by simpa using hs)
  have ha : SmoothAt 1 (u.eval ∘ torusQuotient) (t x) :=
    (Smooth.of_contDiff (by simpa using hc)).smoothAt
  rw [← diff_congr hu, diff_comp ha ht]
  have h := (hc.differentiable one_ne_zero (t x)).hasFDerivAt
  refine h.congr_fderiv ?_
  ext v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hR]
  exact DFunLike.congr_fun (diff_selfModel ..).symm _

omit [FiniteDimensional ℝ E] in
private lemma grad_mixedRegularity (hB : SmoothAt ⊤ B x)
    (hd : ((tangentBundle X).hom (1 : VectorBundle X E)).MixedSectionWithin n m (fun q => diff (f q)) s p x) :
    MixedRegularityWithin n m (fun q y =>
      (diff (f q) y).comp (((tangentBundle X).frame x y).toContinuousLinearMap.comp (B y))) s p x := by
  change MixedRegularityWithin n m (fun q y =>
    (diff (f q) y).comp ((tangentBundle X).frame x y).toContinuousLinearMap) s p x at hd
  have he : Smooth (n + m)
      (fun z : (D →L[ℝ] E) × ((ι → ℝ) →L[ℝ] D) => z.1.comp z.2) :=
    Smooth.of_contDiff (contDiff_fst.clm_comp contDiff_snd)
  exact (hd.prodMk (MixedRegularityWithin.space (hB.of_le le_top))).post he.smoothAt

omit [FiniteDimensional ℝ D] [DimensionLEFour D] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [HighOrder m] in
private lemma recover
    (hs : (Fintype.card ι : ℝ) / 2 + 1 < m)
    (ht : SmoothAt ⊤ t x)
    {L : (ι → ℝ) →L[ℝ] ℝ} (hL : map t (𝓝 x) = 𝓝[{z | 0 ≤ L z}] (t x))
    {R : X → (ι → ℝ) →L[ℝ] D} (hR : ∀ᶠ y in 𝓝 x, ∀ v, diff t y (R y v) = v)
    {u : P → Modes ι E m} {g : P → Modes ι ((ι → ℝ) →L[ℝ] E) m}
    (hu : SmoothWithin n u s p) (hg : SmoothWithin n g s p)
    (hval : ∀ᶠ z in 𝓝[insert p s] p ×ˢ 𝓝 x,
      (u z.1).eval (torusQuotient (t z.2)) = f z.1 z.2)
    (hgrad : ∀ᶠ z in 𝓝[insert p s] p ×ˢ 𝓝 x,
      (g z.1).eval (torusQuotient (t z.2)) = (diff (f z.1) z.2).comp (R z.2)) :
    ∃ w : P → Modes ι E ((m+1 : ℕ) : ℝ), SmoothWithin n w s p ∧
      ∀ᶠ z in 𝓝[insert p s] p ×ˢ 𝓝 x, (w z.1).eval (torusQuotient (t z.2)) = f z.1 z.2 := by
  obtain ⟨S, hS, V, hV, h⟩ := mem_prod_iff.mp (hval.and hgrad)
  have hU : ∀ᶠ z in 𝓝[{z | 0 ≤ L z}] (t x), ∀ q ∈ S,
      HasFDerivAt ((u q).eval ∘ torusQuotient) ((g q).eval (torusQuotient z)) z := by
    rw [← hL, eventually_map]
    filter_upwards [eventually_eventually_nhds.mpr hV,
      (ht.of_le (show 1 ≤ (⊤ : ℕ∞) from le_top)).eventually, hR] with y hy hty hRy q hq
    rw [(h (a := (q, y)) ⟨hq, hy.self_of_nhds⟩).2]
    exact compat hs hty hRy (hy.mono fun y hy => (h (a := (q, y)) ⟨hq, hy⟩).1)
  obtain ⟨A, hA⟩ := parametrix L (E := E) (.id ..)
    (by linarith) (Nat.cast_succ (R := ℝ) m) hU
  refine ⟨_, (Smooth.of_contDiff A.contDiff).comp_smoothWithin (hu.prodMk hg), ?_⟩
  rw [← hL, eventually_map] at hA
  filter_upwards [hval, tendsto_fst.eventually hS, tendsto_snd.eventually hA]
    with z he hz hA
  exact (hA _ _ (fun y hy => hy z.1 hz)).trans he

variable [HasBoundaryCharts X ⊤]

private lemma step (e : D ≃L[ℝ] (ι → ℝ)) (hι : Fintype.card ι ≤ 4)
    (h : MixedRegularityWithin n m f s p x)
    (hd : ((tangentBundle X).hom (1 : VectorBundle X E)).MixedSectionWithin n m (fun q => diff (f q)) s p x) :
    MixedRegularityWithin n (m+1) f s p x := by
  obtain ⟨t, L, ht, hbij, hL, B, hB, hR⟩ := chart e x
  have hc : SmoothAt ⊤ (torusQuotient ∘ t) x := smooth_torusQuotient.smoothAt.comp ht
  have hb : Function.Bijective (diff (torusQuotient ∘ t) x) := by
    rw [diff_comp smooth_torusQuotient.smoothAt (ht.of_le le_top), diff_torusQuotient]
    exact hbij
  have extend {W : X → Prop} (hw : W x) : ∀ y ∈ ({x} : Set X), W y := by simpa
  obtain ⟨u, hu, he⟩ := exists_modes_of_mixedRegularityWithin hι isCompact_singleton
    (extend ⟨hc, hb⟩) (injOn_singleton ..) (extend h)
  obtain ⟨g, hg, he'⟩ := exists_modes_of_mixedRegularityWithin hι isCompact_singleton
    (extend ⟨hc, hb⟩) (injOn_singleton ..)
    (extend (grad_mixedRegularity hB hd))
  have hs : (Fintype.card ι : ℝ) / 2 + 1 < m := by
    have : (Fintype.card ι : ℝ) ≤ 4 := by exact_mod_cast hι
    have : (16 : ℝ) ≤ m := by exact_mod_cast high_order m
    linarith
  let R := fun y => ((tangentBundle X).frame x y).toContinuousLinearMap.comp (B y)
  obtain ⟨w, hw, hw'⟩ := recover hs ht hL (R := R) hR hu hg (he x rfl) (he' x rfl)
  exact MixedRegularityWithin.of_lift hc hb.2 hw (by rwa [nhdsWithin_prod_eq, nhdsWithin_univ])

public lemma gain
    (h : MixedRegularityWithin n m f s p x)
    (hd : ((tangentBundle X).hom (1 : VectorBundle X E)).MixedSectionWithin n m (fun q => diff (f q)) s p x) :
    MixedRegularityWithin n (m+1) f s p x :=
  step ((Module.finBasis ℝ D).equivFun.toContinuousLinearEquiv) (by simpa using dimension_le_four D) h hd

end Cone
end Yamabe.Sobolev

end

end OAI

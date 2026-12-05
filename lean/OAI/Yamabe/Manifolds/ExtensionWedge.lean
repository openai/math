module

public import OAI.Yamabe.Manifolds.ExtensionDomains
public import Mathlib.Analysis.Calculus.TangentCone.Real
import OAI.Yamabe.Manifolds.ExtensionSeeley

namespace OAI

/-!
# Wedges and extension from them

`ParametricOn.extend_open` extends the entire family to an ambient open set near a
wedge point, with no change in the parameter domain. We allow infinitely
many parameters, infinite differentiability and arbitrary normed spaces.

The induction strips one face at a time. For an extension point on the
wrong side of that face, moving along the common inward vector to a sample
on the right side automatically preserves the other inequalities. No
assumption that faces are linearly independent.
-/

noncomputable section

namespace Yamabe.Manifolds
open Set Filter Topology

variable {E F P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P]
variable {s t : Set E} {x v : E} {I : Finset (E →L[ℝ] ℝ)}
  {n : ℕ∞} {f : P → E → F} {u : Set P} {r : ℝ}

namespace Seeley

def cone (I : Finset (E →L[ℝ] ℝ)) (x : E) := {y | ∀ i ∈ I, i x ≤ i y}

lemma cone_convex : Convex ℝ (cone I x) := by
  intro y hy z hz a b ha hb hab i hi
  rw [map_add, map_smul, map_smul]
  exact convex_Ici (i x) (show i y ∈ _ from hy i hi) (show i z ∈ _ from hz i hi) ha hb hab

lemma cone_unique (hv : ∀ i ∈ I, 0 < i v) : UniqueDiffOn ℝ (cone I x) := by
  apply uniqueDiffOn_convex cone_convex
  refine ⟨x + v, mem_interior_iff_mem_nhds.mpr ?_⟩
  exact I.eventually_all.mpr fun i hi =>
    i.continuous.continuousAt (Ici_mem_nhds (show i x < i (x+v) by simpa using hv i hi))

lemma cut_wedge (hs : IsWedgeAt s x) :
    ∃ I : Finset (E →L[ℝ] ℝ), ∃ v : E, (∀ i ∈ I, 0 < i v) ∧ ∃ r : ℝ, 0 < r ∧
      s ∩ Metric.ball x r = cone I x ∩ Metric.ball x r := by
  obtain ⟨I,v,hv,h⟩ := hs
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨I,v,hv,r,hr, Subset.antisymm (fun y hy => ⟨(hr' hy.2).mp hy.1, hy.2⟩)
    (fun y hy => ⟨(hr' hy.2).mpr hy.1, hy.2⟩)⟩

end Seeley
open Seeley

public section

namespace IsWedgeAt

theorem mem (hs : IsWedgeAt s x) : x ∈ s := by
  obtain ⟨_,_,_,h⟩ := hs
  exact h.self_of_nhds.mpr fun _ _ => le_rfl

theorem congr (hs : IsWedgeAt s x) (ht : t =ᶠ[𝓝 x] s) : IsWedgeAt t x := by
  obtain ⟨I,v,hv,h⟩ := hs
  exact ⟨I,v,hv,(ht.and h).mono fun _ hy => (iff_of_eq hy.1).trans hy.2⟩

theorem inter (hs : IsWedgeAt s x) (ht : t ∈ 𝓝 x) : IsWedgeAt (s ∩ t) x :=
  hs.congr (by filter_upwards [ht] with y hy; exact propext (and_iff_left hy))

theorem of_mem (h : s ∈ 𝓝 x) : IsWedgeAt s x :=
  ⟨∅,0,by simp,by filter_upwards [h] with y hy; simp [hy]⟩

theorem exists_ball (hs : IsWedgeAt s x) :
    ∃ r : ℝ, 0 < r ∧ Convex ℝ (s ∩ Metric.ball x r) ∧ UniqueDiffOn ℝ (s ∩ Metric.ball x r) := by
  obtain ⟨I,v,hv,r,hr,h⟩ := cut_wedge hs
  refine ⟨r,hr,?_⟩
  rw [h]
  exact ⟨cone_convex.inter (convex_ball _ _), (cone_unique hv).inter Metric.isOpen_ball⟩

theorem local_convex (hs : IsWedgeAt s x) :
    ∃ t ∈ 𝓝[s] x, t ⊆ s ∧ Convex ℝ t := by
  obtain ⟨r,hr,hc,_⟩ := hs.exists_ball
  exact ⟨_, inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x hr), inter_subset_left, hc⟩

theorem uniqueDiffWithinAt (hs : IsWedgeAt s x) : UniqueDiffWithinAt ℝ s x := by
  obtain ⟨r,hr,_,hu⟩ := hs.exists_ball
  exact (hu x ⟨hs.mem, Metric.mem_ball_self hr⟩).mono inter_subset_left

/-- Criterion with a finite system of (possibly inactive) constraints. -/
theorem of_finset {ι : Type*} (T : Finset ι) (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) (v : E)
    (hx : x ∈ s)
    (hs : ∀ᶠ y in 𝓝 x, y ∈ s ↔ ∀ i ∈ T, b i ≤ L i y)
    (hv : ∀ i ∈ T, b i = L i x → 0 < L i v) :
    IsWedgeAt s x := by
  classical
  let A := T.filter fun i => b i = L i x
  refine ⟨A.image L, v, ?_, ?_⟩
  · intro _ h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
    exact hv i hi he
  · have off : ∀ᶠ y in 𝓝 x, ∀ i ∈ T, b i < L i x → b i ≤ L i y := by
      apply T.eventually_all.mpr
      intro i _
      by_cases h : b i < L i x
      · filter_upwards [(L i).continuous.continuousAt (Ici_mem_nhds h)] with y hy _ using hy
      · simp [h]
    filter_upwards [hs, off] with y hy off
    rw [hy]
    constructor
    · intro h _ hmem
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hmem
      obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
      exact he.ge.trans (h i hi)
    · intro h i hi
      rcases (hs.self_of_nhds.mp hx i hi).lt_or_eq with hlt | he
      · exact off i hi hlt
      · exact he.le.trans (h _ (Finset.mem_image_of_mem L (Finset.mem_filter.mpr ⟨hi,he⟩)))

theorem eventually (hs : IsWedgeAt s x) : ∀ᶠ y in 𝓝[s] x, IsWedgeAt s y := by
  obtain ⟨I,v,hv,h⟩ := hs
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds h.eventually_nhds] with y hy hy'
  exact of_finset I id (fun i => i x) v hy hy' (fun i hi _ => hv i hi)

theorem halfspace (L : E →L[ℝ] ℝ) {a : ℝ} (hx : a ≤ L x) :
    IsWedgeAt {y | a ≤ L y} x := by
  by_cases h : ∃ v, 0 < L v
  · obtain ⟨v,hv⟩ := h
    exact of_finset ({()} : Finset Unit) (fun _ => L) (fun _ => a) v hx
      (by simp) (fun _ _ _ => hv)
  · apply of_mem
    exact Filter.Eventually.of_forall fun y =>
      hx.trans (le_of_not_gt fun hy => h ⟨x-y, by simpa using hy⟩)

theorem prod {s' : Set F} {x' : F} (hs : IsWedgeAt s x) (hs' : IsWedgeAt s' x') :
    IsWedgeAt (s ×ˢ s') (x,x') := by
  classical
  obtain ⟨I,v,hv,h⟩ := hs
  obtain ⟨I',v',hv',h'⟩ := hs'
  let L (i : E →L[ℝ] ℝ) := i.comp (ContinuousLinearMap.fst ℝ E F)
  let R (i : F →L[ℝ] ℝ) := i.comp (ContinuousLinearMap.snd ℝ E F)
  refine ⟨I.image L ∪ I'.image R, (v,v'), ?_, ?_⟩
  · rw [Finset.forall_mem_union]
    simp [L, R]
    exact ⟨hv, hv'⟩
  · filter_upwards [continuous_fst.continuousAt.eventually h,
      continuous_snd.continuousAt.eventually h'] with z hz hz'
    rw [mem_prod, hz, hz']
    rw [Finset.forall_mem_union]
    simp [L, R]

end IsWedgeAt

theorem ParametricOn.inter (hf : ParametricOn n f u s) (ht : IsOpen t) : ParametricOn n f u (s ∩ t) :=
  ⟨fun p hp => (hf.1 p hp).mono inter_subset_left, fun k hk =>
    ((hf.2 k hk).mono (prod_mono Subset.rfl inter_subset_left)).congr
      (fun _ hz => iteratedFDerivWithin_inter_open ht hz.2.2)⟩

end

namespace Seeley

lemma extend_cone (hv : ∀ i ∈ I, 0 < i v) (hr : 0 < r)
    (hf : ParametricOn n f u (cone I x ∩ Metric.ball x r)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧ ∃ g, ParametricOn n g u (Metric.ball x δ) ∧
      ∀ p ∈ u, EqOn (g p) (f p) (cone I x ∩ Metric.ball x δ) := by
  classical
  induction I using Finset.induction_on generalizing f r with
  | empty =>
    exact ⟨r,hr,le_rfl,f,by simpa [cone] using hf,fun _ _ _ _ => rfl⟩
  | @insert L I _ ih =>
    have hv' : ∀ i ∈ I, 0 < i v := fun i hi => hv i (Finset.mem_insert_of_mem hi)
    have hL := hv L (Finset.mem_insert_self ..)
    let D : Face E := {
      heightFunction := L.toContinuousAffineMap - ContinuousAffineMap.const ℝ E (L x)
      transverseVector := (L v)⁻¹ • v
      deriv_heightFunction := by
        change L ((L v)⁻¹ • v) - 0 = 1
        rw [sub_zero, map_smul, smul_eq_mul, inv_mul_cancel₀ hL.ne']
    }
    have hm (y : E) :
        y ∈ cone (insert L I) x ↔ 0 ≤ D.heightFunction y ∧ y ∈ cone I x := by
      change _ ↔ 0 ≤ L y - L x ∧ _
      simp [cone]
    obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp
      (D.locality (x := x) (sub_self _) (Metric.ball_mem_nhds x hr))
    let t := cone I x ∩ Metric.ball x (min d r)
    have hh : D.SampleDomain (cone (insert L I) x ∩ Metric.ball x r) t := by
      constructor
      · exact fun y hy => ⟨(hm y).mpr ⟨hy.2, hy.1.1⟩,
          Metric.ball_subset_ball (min_le_right d r) hy.1.2⟩
      · rintro y ⟨⟨hy,hy'⟩, hyh : D.heightFunction y ≤ 0⟩ b hb hb'
        refine ⟨(hm _).mpr ⟨?_,?_⟩,
          hd' (Metric.ball_subset_ball (min_le_left d r) hy') b hb'⟩
        · rw [D.heightFunction_sample]
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hyh
        · intro i hi
          have hvD : 0 ≤ i D.transverseVector := by
            change 0 ≤ i ((L v)⁻¹ • v)
            rw [map_smul, smul_eq_mul]
            exact mul_nonneg (by positivity) (hv' i hi).le
          rw [D.sample_eq, map_add, map_smul, smul_eq_mul]
          exact (hy i hi).trans (le_add_of_nonneg_right <| mul_nonneg
            (mul_nonneg_of_nonpos_of_nonpos (by linarith) hyh) hvD)
    have hrfl := Face.parametric_reflect hf ((cone_unique hv).inter Metric.isOpen_ball) hh
      (cone_convex.inter (convex_ball _ _)) ((cone_unique hv').inter Metric.isOpen_ball)
    obtain ⟨δ,hδ,hδ',g,hg,he⟩ := ih hv' (lt_min hd hr) hrfl
    refine ⟨δ,hδ,hδ'.trans (min_le_right ..),g,hg,?_⟩
    rintro p hp y ⟨hy,hy'⟩
    obtain ⟨hyh,hy⟩ := (hm y).mp hy
    exact (he p hp ⟨hy,hy'⟩).trans (ite_eq_left hyh)

end Seeley

public section

/-- Extend the family near a wedge point. -/
theorem ParametricOn.extend_open (hf : ParametricOn n f u s) (hs : IsWedgeAt s x) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ ∃ g, ParametricOn n g u V ∧
      ∀ p ∈ u, EqOn (g p) (f p) (s ∩ V) := by
  obtain ⟨I,v,hv,r,hr,h⟩ := cut_wedge hs
  have hf' : ParametricOn n f u (cone I x ∩ Metric.ball x r) :=
    h ▸ hf.inter Metric.isOpen_ball
  obtain ⟨δ,hδ,hδ',g,hg,he⟩ := extend_cone hv hr hf'
  refine ⟨_, Metric.isOpen_ball, Metric.mem_ball_self hδ, g,hg,?_⟩
  intro p hp y hy
  have hy' : y ∈ s ∩ Metric.ball x r := ⟨hy.1, Metric.ball_subset_ball hδ' hy.2⟩
  rw [h] at hy'
  exact he p hp ⟨hy'.1, hy.2⟩

theorem ParametricOn.extend (hf : ParametricOn n f u s) (hs : IsWedgeAt s x) :
    ∃ V ∈ 𝓝 x, ∃ g, ParametricOn n g u V ∧ ∀ p ∈ u, EqOn (g p) (f p) (s ∩ V) := by
  obtain ⟨V,hV,hx,h⟩ := hf.extend_open hs
  exact ⟨V,hV.mem_nhds hx,h⟩

theorem IsWedgeAt.extend_contDiffOn {f : E → F} (hs : IsWedgeAt s x)
    (hf : ContDiffOn ℝ n f s) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ ∃ g, ContDiffOn ℝ n g V ∧ EqOn g f (s ∩ V) := by
  obtain ⟨r,hr,_,hu⟩ := hs.exists_ball
  have h : ParametricOn n (fun _ : Unit => f) univ (s ∩ Metric.ball x r) :=
    (ParametricJet.of_contDiffOn (hf.mono inter_subset_left) hu).parametric hu
  obtain ⟨V,hV,hx,g,hg,he⟩ := h.extend_open (hs.inter (Metric.ball_mem_nhds x hr))
  exact ⟨V ∩ Metric.ball x r, hV.inter Metric.isOpen_ball, ⟨hx, Metric.mem_ball_self hr⟩,
    g (), (hg.1 () trivial).mono inter_subset_left,
    fun _ hy => he () trivial ⟨⟨hy.1,hy.2.2⟩,hy.2.1⟩⟩

end
end Yamabe.Manifolds

end

end OAI

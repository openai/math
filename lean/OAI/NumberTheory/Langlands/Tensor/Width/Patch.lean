module

public import OAI.NumberTheory.Langlands.Tensor.WidthBasic
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual
import OAI.NumberTheory.Langlands.Tensor.Width.Homogeneous
import Mathlib.Tactic.Module

/-!
# Patch width

From the patch axioms, identify the width (first tangent, then global)
with Gaussian mean width.
-/

noncomputable section

section

/-! ## Convex width on a patch -/

public section
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.Langlands.Tensor.Width

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

lemma hull_iff {s : Finset E} (hs : s.Nonempty) {x : E} :
    x ∈ convexHull ℝ (s : Set E) ↔ ∀ u : E, ⟪u,x⟫ ≤ suppFun s u := by
  constructor
  · intro hm u
    have sub : (s : Set E) ⊆ {x | ⟪u,x⟫ ≤ suppFun s u} :=
      fun _ hx => le_suppFun hx u
    exact convexHull_min sub (convex_halfSpace_le (innerₗ E u).isLinear _) hm
  · intro hm
    by_contra h
    obtain ⟨f,c,hf,hx⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ..) (s.finite_toSet.isClosed_convexHull ℝ) h
    obtain ⟨u,rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective f
    obtain ⟨y,hy,he⟩ := suppFun_attain hs u
    exact not_lt_of_ge ((hm u).trans_eq he)
      ((hf _ (subset_convexHull _ _ hy)).trans hx)

variable [DecidableEq E]

lemma mean_insert_le {s : Finset E} (hs : s.Nonempty) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) : meanWidth (insert x s) ≤ meanWidth s := by
  apply meanWidth_le
  intro u
  rw [suppFun_insert hs]
  exact max_le ((hull_iff hs).mp hx u) le_rfl

/-- Properties of a width on a Euclidean patch. We only impose
the pair and triple estimates and joint convexity on the patch. -/
structure Patch (S : Set E) (W : Finset E → ℝ) : Prop where
  cv : Convex ℝ S
  pair {x y} : x ∈ S → y ∈ S → W {x,y} = dist x y
  triple {x y z} : x ∈ S → y ∈ S → z ∈ S → W {x,y,z} ≤ meanWidth {x,y,z}
  empty : W ∅ = 0
  mono {s t} : s ⊆ t → W s ≤ W t
  union {s t u : Finset E} : u.Nonempty → u ⊆ s → u ⊆ t →
    W (s ∪ t) + W u ≤ W s + W t
  mix {s t u : Finset E} : (s : Set E) ⊆ S → (t : Set E) ⊆ S →
    ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a+b=1 →
      (∀ z ∈ u, ∃ x ∈ s, ∃ y ∈ t, z = a • x + b • y) →
      W u ≤ a * W s + b * W t

open Finset

namespace Patch

variable {S : Set E} {W : Finset E → ℝ} (h : Patch S W)
variable {x y : E} {s t : Finset E}
include h

lemma nn (s : Finset E) : 0 ≤ W s := by rw [← h.empty]; exact h.mono (empty_subset _)

lemma single (hx : x ∈ S) : W {x} = 0 := by simpa using h.pair hx hx

lemma insert_lip (hx : x ∈ S) (hy : y ∈ S) (hxs : x ∈ s) :
    W (insert y s) ≤ W s + dist x y := by
  have l := h.union (s := s) (t := {x,y}) (singleton_nonempty x)
    (singleton_subset_iff.mpr hxs) (by simp)
  rw [h.single hx, add_zero, h.pair hx hy] at l
  exact (h.mono (by simp)).trans l

lemma insert_cv (hs : (s : Set E) ⊆ S) :
    ConvexOn ℝ S (fun x => W (insert x s)) := by
  refine ⟨h.cv, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  refine h.mix (by simpa using Set.insert_subset hx hs)
    (by simpa using Set.insert_subset hy hs) ha hb hab ?_
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · exact ⟨_, mem_insert_self .., _, mem_insert_self .., rfl⟩
  exact ⟨_, mem_insert_of_mem hz, _, mem_insert_of_mem hz, by rw [← add_smul, hab, one_smul]⟩

lemma hull_union (nt : t.Nonempty) (ht : (t : Set E) ⊆ S)
    (hs : (s : Set E) ⊆ convexHull ℝ (t : Set E)) : W (s ∪ t) ≤ W t := by
  have cheap : convexHull ℝ (t : Set E) ⊆ {x | x ∈ S ∧ W (insert x t) ≤ W t} := by
    refine convexHull_min ?_ ((h.insert_cv ht).convex_le _)
    exact fun x hx => ⟨ht hx, by rw [insert_eq_of_mem (show x ∈ t from hx)]⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s _ ih =>
    rw [coe_insert, Set.insert_subset_iff] at hs
    have h1 := h.union nt (subset_union_right (s₁ := s)) (subset_insert x t)
    rw [union_insert, union_assoc, union_idempotent] at h1
    rw [insert_union]
    linarith only [h1,ih hs.2,(cheap hs.1).2]

lemma supp_le (nt : t.Nonempty) (ht : (t : Set E) ⊆ S)
    (hs : ∀ u, suppFun s u ≤ suppFun t u) : W s ≤ W t := by
  apply (h.mono subset_union_left).trans
  apply h.hull_union nt ht
  exact fun x hx => (hull_iff nt).mpr (fun u => (le_suppFun hx u).trans (hs u))

end Patch
end OAI.NumberTheory.Langlands.Tensor.Width

end
end

section

/-!
## Tangent width on a Euclidean patch

Take the first variation at a collapsed configuration and identify it
by the homogeneous case.
-/

open Filter Topology Finset
open scoped RealInnerProductSpace Pointwise

namespace OAI.NumberTheory.Langlands.Tensor.Width

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {S : Set E} {W : Finset E → ℝ} {p : E} {s t : Finset E}

private def zoom (p : E) (r : ℝ) (s : Finset E) : Finset E :=
  s.image (fun x => r • x + p)

private lemma pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin

private lemma dil {a : ℝ} (ha : 0 < a) :
    Tendsto (· * a) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by
      have i : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using i.mul_const a)
    (pos.mono fun _ hr => mul_pos hr ha)

section Zoom

omit [FiniteDimensional ℝ E]

private lemma small (hp : p ∈ interior S) (s : Finset E) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (zoom p r s : Set E) ⊆ S := by
  have h : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ s, r • x + p ∈ S := by
    rw [Finset.eventually_all]
    intro x _
    have t : Tendsto (fun r : ℝ => r • x + p) (𝓝 0) (𝓝 p) := by
      simpa using (show Continuous (fun r : ℝ => r • x + p) by fun_prop).tendsto 0
    exact t.eventually (mem_interior_iff_mem_nhds.mp hp)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with r hr
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact hr x hx

private lemma zoom_split (p : E) (s : Finset E) (r : ℝ) :
    zoom p r s = s.image (r • ·) + {p} := by
  ext x
  simp [zoom, Finset.mem_add]

private lemma zoom_sup (p) (hs : s.Nonempty) {r} (hr : 0 ≤ r) (u : E) :
    suppFun (zoom p r s) u = r * suppFun s u + ⟪u,p⟫ := by
  rw [zoom_split, suppFun_add (hs.image _) (singleton_nonempty _),
    suppFun_image_smul s hr, suppFun_singleton]

end Zoom

private def tan (S : Set E) (W : Finset E → ℝ) (p : E) (s : Finset E) : ℝ :=
  sInf {v | ∃ r > 0, (zoom p r s : Set E) ⊆ S ∧ v = W (zoom p r s) / r}

namespace Patch

variable (h : Patch S W)
include h

private lemma tan_le {r : ℝ} (hr : 0 < r) (hs : (zoom p r s : Set E) ⊆ S) :
    tan S W p s ≤ W (zoom p r s) / r := by
  refine csInf_le ⟨0, ?_⟩ ⟨r,hr,hs,rfl⟩
  rintro _ ⟨r,hr,_,rfl⟩
  exact div_nonneg (h.nn _) hr.le

private lemma radial_le (hp : p ∈ S) {r R : ℝ} (hr : 0 < r) (le : r ≤ R)
    (hs : (zoom p R s : Set E) ⊆ S) :
    W (zoom p r s) / r ≤ W (zoom p R s) / R := by
  have hR := hr.trans_le le
  rw [div_le_iff₀ hr, div_mul_eq_mul_div, mul_comm _ r, ← div_mul_eq_mul_div]
  have hm := h.mix (u := zoom p r s) hs
    (show (({p} : Finset E) : Set E) ⊆ S by simpa)
    (div_nonneg hr.le hR.le)
    (sub_nonneg.mpr ((div_le_one hR).mpr le)) (by ring)
  rw [h.single hp, mul_zero, add_zero] at hm
  apply hm
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  refine ⟨_, mem_image_of_mem _ hx, _, mem_singleton_self p, ?_⟩
  rw [smul_add, smul_smul, div_mul_cancel₀ _ hR.ne']
  module

private lemma limit (hp : p ∈ interior S) (s : Finset E) :
    Tendsto (fun r => W (zoom p r s) / r) (𝓝[>] 0) (𝓝 (tan S W p s)) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    filter_upwards [pos, small hp s] with r hr hs
    exact hc.trans_le (h.tan_le hr hs)
  · intro c hc
    obtain ⟨r,hr,hs⟩ := (pos.and (small hp s)).exists
    unfold tan at hc
    obtain ⟨_,⟨R,hR,hRS,rfl⟩,hRc⟩ := exists_lt_of_csInf_lt (by exact ⟨_,r,hr,hs,rfl⟩) hc
    filter_upwards [pos, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hR)] with t ht ht'
    exact (h.radial_le (interior_subset hp) ht ht' hRS).trans_lt hRc

private lemma tan_add (hp : p ∈ interior S) (s t : Finset E) :
    tan S W p (s+t) ≤ tan S W p s + tan S W p t := by
  have dil2 := dil (a := 2) (by norm_num)
  refine le_of_tendsto_of_tendsto (h.limit hp _)
    (((h.limit hp s).add (h.limit hp t)).comp dil2) ?_
  filter_upwards [pos, dil2.eventually (small hp s), dil2.eventually (small hp t)]
    with r hr hs ht
  have mix : ∀ z ∈ zoom p r (s+t),
      ∃ x ∈ zoom p (r*2) s, ∃ y ∈ zoom p (r*2) t,
        z = (1/2 : ℝ) • x + (1/2 : ℝ) • y := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp hz
    exact ⟨_, mem_image_of_mem _ hx, _, mem_image_of_mem _ hy, by module⟩
  have hm := h.mix hs ht (by norm_num) (by norm_num) (by norm_num) mix
  refine (div_le_div_of_nonneg_right hm hr.le).trans_eq ?_
  simp only [Function.comp_apply]
  ring

private lemma tan_scale (hp : p ∈ interior S) (s : Finset E) {a : ℝ} (ha : 0 < a) :
    tan S W p (s.image (a • ·)) = a * tan S W p s := by
  apply tendsto_nhds_unique (h.limit hp _)
  refine (((h.limit hp s).comp (dil ha)).const_mul a).congr ?_
  intro r
  simp only [Function.comp_apply, zoom, image_image, Function.comp_def, smul_smul]
  rw [mul_comm, ← div_div, div_mul_cancel₀ _ ha.ne']

private lemma tan_axioms (hp : p ∈ interior S) : Homogeneous (tan S W p) where
  le := by
    intro s t ns nt le
    refine le_of_tendsto_of_tendsto (h.limit hp _) (h.limit hp _) ?_
    filter_upwards [pos, small hp t] with r hr ht
    refine div_le_div_of_nonneg_right (h.supp_le (nt.image _) ht ?_) hr.le
    intro u
    rw [zoom_sup p ns hr.le, zoom_sup p nt hr.le]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (le u) hr.le) _
  pair x y := by
    apply tendsto_nhds_unique (h.limit hp _)
    apply tendsto_const_nhds.congr'
    filter_upwards [pos, small hp {x,y}] with r hr hs
    rw [zoom, image_insert, image_singleton] at hs ⊢
    rw [h.pair (hs (by simp)) (hs (by simp)), dist_add_right, dist_smul₀,
      Real.norm_eq_abs, abs_of_pos hr, mul_div_cancel_left₀ _ hr.ne']
  triple x y z := by
    apply le_of_tendsto (h.limit hp _)
    filter_upwards [pos, small hp {x,y,z}] with r hr hs
    rw [div_le_iff₀ hr, mul_comm]
    have ne := insert_nonempty x {y,z}
    have e : meanWidth (zoom p r {x,y,z}) = r * meanWidth {x,y,z} := by
      rw [zoom_split, meanWidth_add (ne.image _) (singleton_nonempty _),
        meanWidth_singleton, add_zero, meanWidth_image_smul _ hr.le]
    rw [← e]
    rw [zoom, image_insert, image_insert, image_singleton] at hs ⊢
    exact h.triple (hs (by simp)) (hs (by simp)) (hs (by simp))
  union := by
    intro s t u nu hus hut
    refine le_of_tendsto_of_tendsto ((h.limit hp _).add (h.limit hp _))
      ((h.limit hp _).add (h.limit hp _)) ?_
    filter_upwards [pos] with r hr
    rw [← add_div, ← add_div, zoom, image_union]
    exact div_le_div_of_nonneg_right
      (h.union (nu.image _) (image_subset_image hus) (image_subset_image hut)) hr.le
  scale _ := h.tan_scale hp _
  add _ _ := h.tan_add hp _ _

/-- Tangent limit on a shrinking copy of s. -/
public lemma tangent (hp : p ∈ interior S) (hs : s.Nonempty) :
    Tendsto (fun r : ℝ => W (s.image (fun x => (1-r) • p + r • x)) / r)
      (𝓝[>] 0) (𝓝 (meanWidth s)) := by
  rw [← meanWidth_translate s (-p),
    ← (h.tan_axioms hp).eq (hs.image (· + -p))]
  refine (h.limit hp _).congr ?_
  intro r
  rw [zoom,image_image]
  congr 3
  ext x
  rw [Function.comp_apply]
  module

/-- The tangent limit provides one inequality directly. -/
public lemma lower (hp : (interior S).Nonempty) (ns : s.Nonempty) (hs : (s : Set E) ⊆ S) :
    meanWidth s ≤ W s := by
  obtain ⟨p,hp⟩ := hp
  rw [← meanWidth_translate s (-p),
    ← (h.tan_axioms hp).eq (ns.image (· + -p))]
  have e : zoom p 1 (s.image (· + -p)) = s := by
    rw [zoom,image_image]
    simp [Function.comp_def]
  exact (h.tan_le zero_lt_one (by rwa [e])).trans_eq (by rw [e,div_one])

end Patch
end OAI.NumberTheory.Langlands.Tensor.Width

end

section

/-!
## Global width bound

Variation-on-a-patch argument as in *Arithmetic tensor geometry*
(OpenAI, Dec 2026), Flat diagonal law. To simplify, make the variation
one insertion at a time and telescope instead of integrating.
-/

open Filter Topology Finset

namespace OAI.NumberTheory.Langlands.Tensor.Width.Patch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {S : Set E} {W : Finset E → ℝ} {s : Finset E} {x p y : E}

variable (h : Patch S W)
include h

/-- First variation comparison on three successive points x,p,y.
The width increment is bounded by the Gaussian increment one step
ahead. Compare across scales at p: use convexity to pass to a small
step, then submodularity (copy) to bound that step by widths of
shrunken copies; these are asymptotic to mean widths. -/
private lemma variation (hs : (s : Set E) ⊆ S) (hx : x ∈ S) (hp : p ∈ interior S)
    (hy : y ∈ S) (he : x + y = p + p) :
    W (insert p s) - W (insert x s) ≤
      meanWidth (insert y (insert p s)) - meanWidth (insert p s) := by
  refine ge_of_tendsto
    ((h.tangent hp (insert_nonempty ..)).sub (h.tangent hp (insert_nonempty ..))) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with r hr
  rw [← sub_div, le_div_iff₀ hr.1]
  let f (z : E) := (1-r) • p + r • z
  have rp := sub_nonneg.mpr hr.2.le
  have ab : 1-r+r = 1 := by ring
  have pv := interior_subset hp
  have l1 : W (insert (f x) s) ≤ (1-r)*W (insert p s) + r*W (insert x s) :=
    (h.insert_cv hs).2 pv hx rp hr.1.le ab
  have l2 : W (insert p s) ≤ (1/2)*W (insert (f x) s) + (1/2)*W (insert (f y) s) := by
    have eq : (1/2:ℝ) • f x + (1/2:ℝ) • f y = p := by
      unfold f
      rw [← smul_add, add_add_add_comm, ← smul_add r, he]
      module
    conv_lhs => rw [← eq]
    exact (h.insert_cv hs).2 (h.cv pv hx rp hr.1.le ab) (h.cv pv hy rp hr.1.le ab)
      (by norm_num) (by norm_num) (by norm_num)
  let a := insert p s
  let b := a.image f
  let c := (insert y a).image f
  have na : a.Nonempty := insert_nonempty ..
  have l3 : W (b ∪ a) ≤ W a := by
    have sub := subset_convexHull ℝ (a : Set E)
    apply h.hull_union na (by simpa [a] using Set.insert_subset pv hs)
    intro z hz
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
    exact convex_convexHull ℝ _ (sub (mem_insert_self ..)) (sub hz') rp hr.1.le ab
  have bc : b ⊆ c := image_subset_image (subset_insert ..)
  have l4 := h.union (na.image f) (subset_union_left (s₂ := a)) bc
  have l5 : W (insert (f y) s) ≤ W (b ∪ a ∪ c) := by
    apply h.mono
    rw [insert_subset_iff]
    exact ⟨mem_union_right _ (mem_image_of_mem _ (mem_insert_self ..)),
      (subset_insert p s).trans (subset_union_right.trans subset_union_left)⟩
  linarith only [l1,l2,l3,l4,l5]

private lemma toward {v : E} {n : ℕ} (h0 : (0:E) ∈ interior S)
    (hy : (n+1 : ℝ) • v ∈ S) :
    (n:ℝ) • v ∈ interior S ∧
    (n:ℝ) • v ∈ convexHull ℝ ({0,(n+1:ℝ) • v} : Set E) := by
  let b := (n:ℝ) / (n+1)
  have hb : 0 ≤ b := by unfold b; positivity
  have ha : 0 < 1-b := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  have e : (1-b) • (0:E) + b • ((n+1:ℝ) • v) = (n:ℝ) • v := by
    rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ (by positivity)]
  rw [← e]
  refine ⟨h.cv.combo_interior_closure_mem_interior h0 (subset_closure hy) ha hb (by ring),
    convex_convexHull ℝ _ (subset_convexHull _ _ (by simp)) (subset_convexHull _ _ (by simp))
      ha.le hb (by ring)⟩

private lemma offset (h0 : (0:E) ∈ interior S)
    (hs : (s : Set E) ⊆ S) (hs0 : 0 ∈ s) (hsw : W s ≤ meanWidth s)
    (v : E) (n : ℕ) (hy : (n+1 : ℝ) • v ∈ S) :
    W (insert ((n:ℝ) • v) s) ≤ meanWidth (insert ((n+1:ℝ) • v) s) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_smul, insert_eq_of_mem hs0]
    exact hsw.trans (meanWidth_mono (subset_insert ..))
  | succ n ih =>
    obtain ⟨hp,hull⟩ := h.toward h0 hy
    rw [Nat.cast_succ] at hp hull hy ⊢
    have hx := (h.toward h0 (interior_subset hp)).1
    have hv := h.variation hs (interior_subset hx) hp hy (by module)
    rw [insert_comm] at hv
    have hp' : (n+1:ℝ) • v ∈
        convexHull ℝ ((insert ((n+1+1:ℝ) • v) s : Finset E) : Set E) := by
      refine convexHull_mono ?_ hull
      simp [Set.pair_subset_iff, hs0]
    linarith only [hv, ih (interior_subset hp),
      mean_insert_le (insert_nonempty ..) hp']

private lemma insert_point (h0 : (0:E) ∈ interior S)
    (hs : (s : Set E) ⊆ S) (hs0 : 0 ∈ s) (hsw : W s ≤ meanWidth s) (hy : y ∈ S) :
    W (insert y s) ≤ meanWidth (insert y s) := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨n,hn⟩ := exists_nat_gt (‖y‖/ε)
  let v := (n+1:ℝ)⁻¹ • y
  have e : (n+1:ℝ) • v = y := smul_inv_smul₀ (by positivity) _
  have hy' : (n+1:ℝ) • v ∈ S := e.symm ▸ hy
  have hp := (h.toward h0 hy').1
  have hi := h.insert_lip (interior_subset hp) hy (mem_insert_self _ s)
  have hv := h.offset h0 hs hs0 hsw v n hy'
  rw [e] at hv
  have hd : dist ((n:ℝ) • v) y ≤ ε := by
    rw [dist_comm, dist_eq_norm, ← e, add_smul, one_smul, add_sub_cancel_left]
    rw [show ‖v‖ = (n+1:ℝ)⁻¹ * ‖y‖ by
          unfold v
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)],
      inv_mul_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ he] at hn
    linarith
  exact (h.mono (insert_subset_insert y (subset_insert ..))).trans (hi.trans (add_le_add hv hd))

/-- On a full-dimensional patch, if the origin is interior and also
in the hull of the test set. -/
public theorem eq (h0 : (0:E) ∈ interior S)
    (ns : s.Nonempty) (hs : (s : Set E) ⊆ S)
    (hs0 : (0:E) ∈ convexHull ℝ (s : Set E)) :
    W s = meanWidth s := by
  have up (t : Finset E) (ht : (t : Set E) ⊆ S) :
      W (insert 0 t) ≤ meanWidth (insert 0 t) := by
    induction t using Finset.induction_on with
    | empty => simp [h.single (interior_subset h0)]
    | @insert x t _ ih =>
      rw [coe_insert, Set.insert_subset_iff] at ht
      rw [insert_comm]
      exact h.insert_point h0 (by simpa using Set.insert_subset (interior_subset h0) ht.2)
        (mem_insert_self ..) (ih ht.2) ht.1
  exact le_antisymm ((h.mono (subset_insert 0 s)).trans
      ((up s hs).trans (mean_insert_le ns hs0)))
    (h.lower ⟨_,h0⟩ ns hs)

end OAI.NumberTheory.Langlands.Tensor.Width.Patch

end

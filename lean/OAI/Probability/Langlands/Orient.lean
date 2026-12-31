module

public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# A Stone-Weierstrass separation lemma and integral comparison

For coupling local worlds.
-/

open Topology Filter

namespace OAI.Probability.Langlands.Orient

variable {J Y Z : Type*} [TopologicalSpace J] [TopologicalSpace Y] [TopologicalSpace Z]
  [CompactSpace J] [CompactSpace Y] [CompactSpace Z] [Nonempty J] [Nonempty Y]

lemma cover {ι : Type*} (p : ι → J → Prop) (o : ∀ i, IsOpen {x | p i x})
    (h : ∀ x, ∃ i, p i x)
    (d : ∀ i j, ∃ k, ∀ x, p i x ∨ p j x → p k x) :
    ∃ i, ∀ x, p i x := by
  have : Nonempty ι := (h (Classical.ofNonempty)).nonempty
  obtain ⟨i, hi⟩ := isCompact_univ.elim_directed_cover _ o
    (fun x _ ↦ Set.mem_iUnion.mpr (h x)) fun i j ↦
      (d i j).imp fun _ hk ↦ ⟨fun x h ↦ hk x (.inl h), fun x h ↦ hk x (.inr h)⟩
  exact ⟨i, fun _ ↦ hi trivial⟩

lemma clamp (A : Subalgebra ℝ C(Z, ℝ)) (ha : IsClosed (A : Set C(Z, ℝ)))
    (l : C(J, Z)) (r : C(Y, Z)) (f : C(J, ℝ)) (g : C(Y, ℝ))
    (h : ∀ x y, ∃ a ∈ A, a (l x) < f x ∧ g y < a (r y)) :
    ∃ a ∈ A, (∀ x, a (l x) < f x) ∧ ∀ y, g y < a (r y) := by
  let I := {a // a ∈ A ∧ ∀ y, g y < a (r y)}
  suffices ∃ a : I, ∀ x, a.1 (l x) < f x by
    obtain ⟨a, h⟩ := this
    exact ⟨a, a.property.1, h, a.property.2⟩
  apply cover
  · exact fun a ↦ isOpen_lt (a.1.continuous.comp l.continuous) f.continuous
  · intro x
    suffices ∃ a : {a // a ∈ A ∧ a (l x) < f x}, ∀ y, g y < a.1 (r y) by
      obtain ⟨a, ha⟩ := this
      exact ⟨⟨a, a.property.1, ha⟩, a.property.2⟩
    refine cover _ (fun a ↦ isOpen_lt g.continuous (a.1.continuous.comp r.continuous)) ?_ ?_
    · intro y
      obtain ⟨a, h1, h2, h3⟩ := h x y
      exact ⟨⟨a, h1, h2⟩, h3⟩
    · rintro ⟨a, am, ax⟩ ⟨b, bm, bx⟩
      have hm := ContinuousMap.sup_mem_closed_subalgebra _ ha ⟨a, am⟩ ⟨b, bm⟩
      exact ⟨⟨a ⊔ b, hm, max_lt ax bx⟩, fun y ↦ lt_max_iff.mpr⟩
  · rintro ⟨a, am, ay⟩ ⟨b, bm, by'⟩
    have hm := ContinuousMap.inf_mem_closed_subalgebra _ ha ⟨a, am⟩ ⟨b, bm⟩
    exact ⟨⟨a ⊓ b, hm, fun y ↦ lt_min (ay y) (by' y)⟩, fun x ↦ min_lt_iff.mpr⟩

omit [CompactSpace Z] in
lemma two (A : Subalgebra ℝ C(Z, ℝ)) (x y : Z) (u v : ℝ)
    (h : (∀ a ∈ A, a x = a y) → v < u) :
    ∃ a ∈ A, a x < u ∧ v < a y := by
  let k := algebraMap ℝ C(Z, ℝ)
  by_cases hx : ∀ a ∈ A, a x = a y
  · obtain ⟨w, h₁, h₂⟩ := exists_between (h hx)
    exact ⟨k w, A.algebraMap_mem _, h₂, h₁⟩
  push Not at hx
  obtain ⟨a, ha, hne⟩ := hx
  let c := (v-u+2) / (a y - a x)
  refine ⟨k (u-1) + k c * (a - k (a x)), A.add_mem (A.algebraMap_mem _)
    (A.mul_mem (A.algebraMap_mem _) (A.sub_mem ha (A.algebraMap_mem _))), ?_⟩
  change u-1 + c * (a x - a x) < u ∧ v < u-1 + c * (a y - a x)
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm)]
  constructor <;> linarith

/-- A function in a subalgebra can interpolate between continuous bounds on two
compact spaces (mapping to the ambient space), up to any ε. Compatibility
required just on pairs not separated by the algebra. -/
public lemma sandwich (A : Subalgebra ℝ C(Z, ℝ))
    (l : C(J, Z)) (r : C(Y, Z)) (f : C(J, ℝ)) (g : C(Y, ℝ))
    (h : ∀ x y, (∀ a ∈ A, a (l x) = a (r y)) → g y ≤ f x)
    {ε : ℝ} (he : 0 < ε) :
    ∃ a ∈ A, (∀ x, a (l x) < f x + ε) ∧ ∀ y, g y - ε < a (r y) := by
  obtain ⟨b, hb, hL, hR⟩ := clamp A.topologicalClosure A.isClosed_topologicalClosure
    l r (f + .const _ (ε/2)) g (fun x y ↦ two _ _ _ _ _ fun heq ↦
      (h x y (fun a ha ↦ heq a (A.le_topologicalClosure ha))).trans_lt
        (show f x < f x + ε/2 by linarith))
  · obtain ⟨a, ha, hd⟩ := Metric.mem_closure_iff.mp hb _ (half_pos he)
    have hclose z := abs_lt.mp ((ContinuousMap.dist_apply_le_dist z).trans_lt hd)
    refine ⟨a, ha, ?_, ?_⟩
    · intro x
      have : b (l x) < f x + ε/2 := hL x
      linarith [(hclose (l x)).1]
    · intro y
      linarith [hR y, (hclose (r y)).2]

open MeasureTheory

variable {I X α : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]
  [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {U : Filter I} {see : J → Filter (I × X)}
  {c : α → C(J ⊕ Y, ℝ)} {p : α → I → C(X, ℝ)}

lemma words {M : Type*} [Monoid M] (t : α → M)
    {x} (hx : x ∈ Submonoid.closure (Set.range t)) :
    ∃ l : List α, (l.map t).prod = x := by
  induction hx using Submonoid.closure_induction with
  | one => exact ⟨[], rfl⟩
  | mem _ h =>
    obtain ⟨y, rfl⟩ := h
    exact ⟨[y], by simp⟩
  | mul _ _ _ _ h g =>
    obtain ⟨l, rfl⟩ := h
    obtain ⟨m, rfl⟩ := g
    exact ⟨l ++ m, by simp⟩


public lemma intC (f : C(X, ℝ)) : Integrable f μ := by
  refine (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable ?_
  exact Eventually.of_forall f.norm_coe_le_norm

variable (limits : ∀ a j, Tendsto (fun z : I × X ↦ p a z.1 z.2) (see j)
    (𝓝 (c a (.inl j))))
  (moments : ∀ l : List α, Tendsto
    (fun i ↦ ∫ x, (l.map fun a ↦ p a i).prod x ∂μ) U
    (𝓝 (∫ y, (l.map c).prod (.inr y) ∂ν)))

include limits moments in
omit [CompactSpace J] [Nonempty J] [Nonempty Y] in
lemma cross (r : C(Y, J ⊕ Y)) (hr : ∀ y, r y = .inr y)
    (a : C(J ⊕ Y, ℝ)) (ha : a ∈ Algebra.adjoin ℝ (Set.range c)) :
    ∃ A : I → C(X, ℝ), (∀ j, Tendsto (fun z : I × X ↦ A z.1 z.2) (see j)
      (𝓝 (a (.inl j)))) ∧
      Tendsto (fun i ↦ ∫ x, A i x ∂μ) U (𝓝 (∫ y, (a.comp r) y ∂ν)) := by
  change a ∈ (Algebra.adjoin ℝ (Set.range c)).toSubmodule at ha
  rw [Algebra.adjoin_eq_span] at ha
  induction ha using Submodule.span_induction with
  | zero =>
    exact ⟨fun _ ↦ 0, fun _ ↦ tendsto_const_nhds, by simp [tendsto_const_nhds]⟩
  | mem a ha =>
    obtain ⟨l, rfl⟩ := words c ha
    refine ⟨fun i ↦ (l.map fun a ↦ p a i).prod, fun j ↦ ?_, ?_⟩
    · clear ha
      induction l with
      | nil => exact tendsto_const_nhds
      | cons a _ ih =>
        simp only [List.map_cons, List.prod_cons]
        exact (limits a j).mul ih
    · simpa only [ContinuousMap.comp_apply, hr] using moments l
  | add a b _ _ ia ib =>
    obtain ⟨A, la, ma⟩ := ia
    obtain ⟨B, lb, mb⟩ := ib
    refine ⟨fun i ↦ A i + B i, fun j ↦ (la j).add (lb j), ?_⟩
    change Tendsto (fun i ↦ ∫ x, A i x + B i x ∂μ) U
      (𝓝 (∫ y, a.comp r y + b.comp r y ∂ν))
    simp only [integral_add (intC _) (intC _)]
    exact ma.add mb
  | smul t a _ ia =>
    obtain ⟨A, la, ma⟩ := ia
    refine ⟨fun i ↦ t • A i, fun j ↦ (la j).const_mul t, ?_⟩
    change Tendsto (fun i ↦ ∫ x, t * A i x ∂μ) U
      (𝓝 (∫ y, t * a.comp r y ∂ν))
    simp only [integral_const_mul]
    exact ma.const_mul _

include limits moments in
/-- Transfer a functional inequality on all matched coordinates to an
integral inequality. Think of J as a compactification of X along filter U:
its point j has filter see j witnessing the limit coordinates j and an X-projection.
The filter chain is jointly exhaustive ("reflect"). The mixed moments of
the coordinates on X tend to those on Y. -/
public theorem compare [NeBot U] (old : C(J, X))
    (lim_old : ∀ j, Tendsto Prod.snd (see j) (𝓝 (old j)))
    (reflect : ∀ S : I × X → Prop, (∀ j, ∀ᶠ z in see j, S z) →
      ∀ᶠ i in U, ∀ x, S (i, x))
    (f : C(X, ℝ)) (g : C(Y, ℝ))
    (h : ∀ j y, (∀ t, c t (.inl j) = c t (.inr y)) → g y ≤ f (old j)) :
    (∫ y, g y ∂ν) ≤ ∫ x, f x ∂μ := by
  refine le_of_forall_pos_le_add fun ε he ↦ ?_
  let l : C(J, J ⊕ Y) := ⟨_, continuous_inl⟩
  let r : C(Y, J ⊕ Y) := ⟨_, continuous_inr⟩
  obtain ⟨a, ha, left, right⟩ := sandwich (Algebra.adjoin ℝ (Set.range c))
    l r (f.comp old) g (fun j y hj ↦ h j y fun t ↦
      hj _ (Algebra.subset_adjoin (Set.mem_range_self t))) (half_pos he)
  obtain ⟨A, la, ma⟩ := cross limits moments r (fun _ ↦ rfl) a ha
  have upper := reflect (fun z ↦ A z.1 z.2 < f z.2 + ε/2)
    (fun j ↦ (la j).eventually_lt
      (((f.continuous.tendsto _).comp (lim_old j)).add_const _) (left j))
  have h₁ : (∫ y, a.comp r y ∂ν) ≤ ∫ x, f x + ε/2 ∂μ := by
    apply le_of_tendsto ma
    exact upper.mono fun i hi ↦ integral_mono (intC _) ((intC f).add (integrable_const _))
      fun x ↦ (hi x).le
  have h₂ : (∫ y, g y - ε/2 ∂ν) ≤ ∫ y, a.comp r y ∂ν :=
    integral_mono ((intC g).sub (integrable_const _)) (intC _) fun y ↦ (right y).le
  have h₃ := h₂.trans h₁
  rw [integral_sub (intC g) (integrable_const _),
    integral_add (intC f) (integrable_const _)] at h₃
  simp at h₃
  linarith

end OAI.Probability.Langlands.Orient

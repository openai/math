module

public import Mathlib.Analysis.Convex.Topology

namespace OAI

/-!
Two propagation lemmas used for parallel transport:
* a transitive relation which holds locally propagates across a connected set;
* a locally solvable continuation problem on an interval, with uniqueness,
  is globally solvable (functions not assumed continuous).
-/

public section

open Set Filter Topology

namespace Yamabe.Manifolds.Continue

variable {X : Type*} [TopologicalSpace X]

theorem constant {s : Set X} (hs : IsPreconnected s) {P : X → Prop}
    (hloc : ∀ x ∈ s, ∀ᶠ y in 𝓝[s] x, P x ↔ P y)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) (h : P x) :
    P y := by
  classical
  have hc : ContinuousOn (fun x => decide (P x)) s := by
    intro x hx
    refine (continuousWithinAt_const (b := decide (P x))).congr_of_eventuallyEq ?_ rfl
    filter_upwards [hloc x hx] with y hy
    simp [hy]
  simpa [h] using hs.constant hc hy hx

theorem pairs {s : Set X} (hs : IsPreconnected s) {R : X → X → Prop}
    (htrans : ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ s → R x y → R y z → R x z)
    (hloc : ∀ x ∈ s, ∀ᶠ y in 𝓝[s] x, R x y ∧ R y x)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    R x y := by
  refine constant (P := R x) hs ?_ hx hy (((hloc x hx).self_of_nhdsWithin hx).1)
  intro z hz
  filter_upwards [hloc z hz, self_mem_nhdsWithin] with w h hw
  exact ⟨fun a => htrans hx hz hw a h.1, fun a => htrans hx hw hz a h.2⟩
/-- Open interval within `s`. -/
structure Patch (s u : Set ℝ) : Prop where
  sub : u ⊆ s
  mem : ∀ x ∈ u, u ∈ 𝓝[s] x
  convex : Convex ℝ u

variable {s u v : Set ℝ}

theorem Patch.inter (hu : Patch s u) (hv : Patch s v) : Patch s (u ∩ v) :=
  ⟨inter_subset_left.trans hu.sub,
    fun x hx => inter_mem (hu.mem x hx.1) (hv.mem x hx.2), hu.convex.inter hv.convex⟩

theorem Patch.union (hu : Patch s u) (hv : Patch s v) (h : (u ∩ v).Nonempty) :
    Patch s (u ∪ v) :=
  ⟨union_subset hu.sub hv.sub,
    fun x hx => hx.elim (fun h => mem_of_superset (hu.mem x h) subset_union_left)
      (fun h => mem_of_superset (hv.mem x h) subset_union_right),
    (hu.convex.isPreconnected.union' h hv.convex.isPreconnected).convex⟩

theorem Patch.inter_open (hs : Convex ℝ s) (hu : Convex ℝ u) (ho : IsOpen u) :
    Patch s (s ∩ u) :=
  ⟨inter_subset_left, fun _ hx => inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx.2)), hs.inter hu⟩

theorem global_extension {α : Type*} {P : (ℝ → α) → ℝ → Prop} (hs : Convex ℝ s)
    (hgerm : ∀ x ∈ s, ∀ f g, f =ᶠ[𝓝[s] x] g → P f x → P g x)
    (hloc : ∀ x ∈ s, ∃ u, Patch s u ∧ x ∈ u ∧
      ∀ y ∈ u, ∀ a : α, ∃ f, f y = a ∧ ∀ z ∈ u, P f z)
    (huniq : ∀ u, Patch s u → ∀ f g, (∀ z ∈ u, P f z) → (∀ z ∈ u, P g z) →
      ∀ x ∈ u, f x = g x → EqOn f g u)
    {p : ℝ} (hp : p ∈ s) (a : α) :
    ∃ f, f p = a ∧ ∀ x ∈ s, P f x := by
  classical
  have compare u v (hu : Patch s u) (hv : Patch s v)
      f g (hf : ∀ z ∈ u, P f z) (hg : ∀ z ∈ v, P g z)
      x (hx : x ∈ u ∩ v) (h : f x = g x) :
      EqOn f g (u ∩ v) :=
    huniq _ (hu.inter hv) f g (fun z hz => hf z hz.1) (fun z hz => hg z hz.2) x hx h
  let R (x y : ℝ) : Prop := ∀ b : α, ∃ u f, Patch s u ∧ x ∈ u ∧ y ∈ u ∧
    f x = b ∧ ∀ z ∈ u, P f z
  have hR (z) (hz : z ∈ s) : R p z := by
    refine pairs hs.isPreconnected ?_ ?_ hp hz

    · intro x _ y _ z _ h₁ h₂ b
      obtain ⟨u, f, hu, hx, hy₁, he, hf⟩ := h₁ b
      obtain ⟨v, g, hv, hy₂, hz, h, hg⟩ := h₂ (f y)
      have eq := compare u v hu hv f g hf hg y ⟨hy₁, hy₂⟩ h.symm
      refine ⟨u ∪ v, fun t => if t ∈ u then f t else g t, hu.union hv ⟨y,hy₁,hy₂⟩,
        Or.inl hx, Or.inr hz, by simp [hx, he], ?_⟩
      rintro t (ht|ht)
      · exact hgerm t (hu.sub ht) f _
          (mem_of_superset (hu.mem t ht) (fun _ h => (ite_eq_left h).symm)) (hf t ht)
      · refine hgerm t (hv.sub ht) g _ ?_ (hg t ht)
        filter_upwards [hv.mem t ht] with w hw
        split_ifs with hw'
        · exact (eq ⟨hw',hw⟩).symm
        · rfl
    · intro x hx
      obtain ⟨u, hu, hx, h⟩ := hloc x hx
      have hr (y z) (hy : y ∈ u) (hz : z ∈ u) : R y z := by
        intro b
        obtain ⟨f, hf⟩ := h y hy b
        exact ⟨u, f, hu, hy, hz, hf⟩
      filter_upwards [hu.mem x hx] with y hy
      exact ⟨hr _ _ hx hy, hr _ _ hy hx⟩
  have : Nonempty α := ⟨a⟩
  choose! u f hu hp' hx he hf using fun x hx => hR x hx a

  refine ⟨fun x => f x x, he p hp, ?_⟩
  intro y hy
  refine hgerm y hy (f y) _ ?_ (hf y hy y (hx y hy))
  filter_upwards [(hu y hy).mem y (hx y hy)] with x hx'
  have hx₀ := (hu y hy).sub hx'
  exact compare _ _ (hu y hy) (hu x hx₀) _ _ (hf y hy) (hf x hx₀) p
    ⟨hp' y hy,hp' x hx₀⟩ ((he y hy).trans (he x hx₀).symm) ⟨hx', hx x hx₀⟩

end Yamabe.Manifolds.Continue

end

end OAI

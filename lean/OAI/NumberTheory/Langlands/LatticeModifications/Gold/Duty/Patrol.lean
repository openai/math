module

public import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Margins

/-! # Binary patrols in a plaque geometry -/

@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Set OAI.NumberTheory.Langlands.Plaque
open scoped Pointwise

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty

open Topology.Langlands

variable {J L H : Type} [Group J] [MulAction Jᵐᵒᵖ L] [Group H]
  [MeasurableSpace J] [MeasurableSpace L] [MeasurableSpace H]
  [TopologicalSpace J] [TopologicalSpace L] [TopologicalSpace H]
  {G : Geo J L H} {K : Subgroup J}

def mat (G : Geo J L H) (K : Subgroup J) (u : Set L) := G.Small u ∧ Plaques.Fixed K u

def reach (G : Geo J L H) (K : Subgroup J) (p : Jordan G.ν) (a b : L) :=
  b ∈ (Geo.Foot.mk (G := G) a p).tube K

def Sees (G : Geo J L H) (K : Subgroup J) (C : Set L) (V : Set H) :=
  ∀ a ∈ C, InjOn (G.view a) (V ×ˢ ((K : Set J) ×ˢ univ))

def Covers (G : Geo J L H) (K : Subgroup J) (Ω : Jordan G.ν) (u w : Set L) :=
  ∀ a ∈ u, ∀ b, reach G K Ω a b → b ∈ w

omit [Group H] [TopologicalSpace H] in
lemma mat_diff {u v : Set L} (hu : mat G K u) (hv : mat G K v) : mat G K (u \ v) :=
  ⟨hu.1.sdiff hv.1.toLarge, fun _ h ↦ by rw [preimage_sdiff, hu.2 _ h, hv.2 _ h]⟩

variable (ok : G.OK)

include ok

lemma reach.trans {p q r : Jordan G.ν} {a b c} (ha : reach G K p a b) (hb : reach G K q b c)
    (hr : ∀ s ∈ p, ∀ t ∈ q, s * t ∈ r) : reach G K r a c := by
  obtain ⟨i,hi,rfl⟩ := ha
  obtain ⟨j,hj,rfl⟩ := hb
  exact ⟨i*j, ⟨hr _ hi.1 _ hj.1, K.mul_mem hi.2.1 hj.2.1, trivial⟩, (ok.act ..).symm⟩

omit ok [Group H] [TopologicalSpace J] [TopologicalSpace L] in
lemma Sees.not_reach {C : Set L} {Ω p : Jordan G.ν} (read : Sees G K C Ω)
    (hp : p ≤ Ω) {a b} (ha : a ∈ C) (h : reach G K (Ω \ p) a b) : ¬ reach G K p a b := by
  obtain ⟨i,hi,rfl⟩ := h
  rintro ⟨j,hj,e⟩
  obtain rfl := read a ha (x₁ := j) (x₂ := i) ⟨hp hj.1,hj.2⟩ ⟨hi.1.1,hi.2⟩ e
  exact hi.1.2 hj.1

omit ok [Group J] [MulAction Jᵐᵒᵖ L] [TopologicalSpace J] [TopologicalSpace L] in
lemma swing [IsTopologicalGroup H] {p q : Jordan G.ν} (h : Margin p q) :
    ∀ᶠ s : H in 𝓝 1, ∀ t ∈ p, s*t ∈ q := by
  obtain ⟨u,v,hu,-,hu1,hv,hv'⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (1 : H))) p.isJordan.compact
    ((isOpen_interior (s := (q : Set H))).preimage continuous_mul)
    (by rintro ⟨s,t⟩ ⟨(rfl : s = 1),ht⟩; simpa using h ht)
  filter_upwards [hu.mem_nhds (hu1 rfl)] with s hs
  exact fun t ht ↦ interior_subset (@hv' (s,t) ⟨hs, hv (subset_closure ht)⟩)

/-- Patrol separating labels reachable with offsets p or q, locally in u. -/
structure Patrol (G : Geo J L H) (K : Subgroup J) (u : Set L) (p q : Jordan G.ν) where
  I : Type
  fin : Finite I
  l : I → Set L
  r : I → Set L
  left (i) : mat G K (l i)
  right (i) : mat G K (r i)
  cover : ∀ a ∈ u, ∃ i, a ∈ l i
  guard (i) : ∀ a ∈ l i, ∀ b, reach G K p a b → b ∈ r i
  fence (i) : ∀ a ∈ l i, ∀ b, reach G K q a b → b ∉ r i

variable [IsTopologicalGroup J] [T2Space J] [LocallyCompactSpace J]
  [SecondCountableTopology J] [BorelSpace J]
  [T2Space L] [LocallyCompactSpace L] [SecondCountableTopology L] [BorelSpace L]
  [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [BorelSpace H]

theorem patrol (k : IsCO K) {u : Set L} (hu : IsCompact (closure u)) {p q c Ω : Jordan G.ν}
    (h : Sees G K (closure u) Ω) (hc : c ≤ Ω)
    (hp : Margin p c) (hq : Margin q (Ω \ c)) : Nonempty (Patrol G K u p q) := by
  let := ok.isHaarMeasure
  obtain ⟨v,hvo,hv,hvp⟩ := Jordan.exists_open G.ν
    (Filter.eventually_iff.mp ((swing hp).and (swing hq)))
  let t (x : closure u) (b : Jordan G.ν) := (Geo.Foot.mk (G := G) x b).tube K
  obtain ⟨s,cover⟩ := hu.elim_finite_subcover (fun x ↦ t x v)
    (fun x ↦ ok.tube_open k.isOpen hvo) (fun x hx ↦
      mem_iUnion.mpr ⟨⟨x,hx⟩,1,⟨hv,K.one_mem,trivial⟩,ok.view_one x⟩)
  have tile (x b) : mat G K (t x b) := ⟨ok.small_tube k _,ok.fixed_tube _ _⟩
  refine ⟨⟨↥s, inferInstance, fun i ↦ t i v, fun i ↦ t i c, fun _ ↦ tile _ _,
    fun _ ↦ tile _ _, ?_, ?_, ?_⟩⟩
  · intro a ha
    obtain ⟨x,hx⟩ := mem_iUnion.mp (cover (subset_closure ha))
    obtain ⟨hx,ha⟩ := mem_iUnion.mp hx
    exact ⟨⟨x,hx⟩,ha⟩
  · intro i a ha b hb
    exact reach.trans (p := v) ok ha hb fun _ hs ↦ (hvp (subset_closure hs)).1
  · intro i a ha b hb
    exact h.not_reach hc i.val.property (reach.trans (p := v) ok ha hb
      fun _ hs ↦ (hvp (subset_closure hs)).2)

lemma exists_mat_superset (k : IsCO K) {C : Set L} (hc : IsCompact C) :
    ∃ u, mat G K u ∧ C ⊆ u := by
  let := ok.isHaarMeasure
  obtain ⟨v,hvo,hv,-⟩ := Jordan.exists_open G.ν (univ_mem (f := 𝓝 (1 : H)))
  let t (x : L) := (Geo.Foot.mk (G := G) x v).tube K
  obtain ⟨s,cover⟩ := hc.elim_finite_subcover t (fun _ ↦ ok.tube_open k.isOpen hvo)
    (fun x _ ↦ mem_iUnion.mpr ⟨x,1,⟨hv,K.one_mem,trivial⟩,ok.view_one x⟩)
  refine ⟨_,?_,cover⟩
  clear cover
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
    exact ⟨.empty, fun _ _ ↦ rfl⟩
  | @insert x s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact ⟨(ok.small_tube k _).union ih.1, fun j hj ↦ by
      rw [preimage_union, ih.2 j hj]
      exact congrArg (· ∪ _) (ok.fixed_tube _ _ j hj)⟩

lemma exists_cover (k : IsCO K) {u : Set L} (hu : IsCompact (closure u)) (Ω : Jordan G.ν) :
    ∃ w, mat G K w ∧ Covers G K Ω u w := by
  let := ok.compact
  obtain ⟨w,h,t⟩ := exists_mat_superset ok k
    ((hu.prod (Ω.isJordan.compact.prod (k.isCompact.prod isCompact_univ))).image ok.continuous)
  refine ⟨w,h,?_⟩
  rintro a ha b ⟨j,hj,rfl⟩
  exact t ⟨(a,j), ⟨subset_closure ha, subset_closure hj.1, hj.2⟩, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty

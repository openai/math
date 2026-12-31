module

public import OAI.LinearAlgebra.Langlands.MonomialBound.Tangent

/-!
# A Cartan decomposition with growth filtration

Data used to prove uniform admissibility. A finitely generated positive
cone of double cosets gives a commuting semigroup in the Hecke algebra at J.
Degree gives an exhaustive multiplicative filtration.
-/

@[expose] public section

namespace OAI.RepresentationTheory.Langlands

open LinearAlgebra.Langlands.MonomialBound

variable {G : Type} [Group G] [TopologicalSpace G]

/-- A Cartan decomposition with respect to a large compact K.
At the level of a compact open subgroup J the positive double cosets
multiply to single double cosets. -/
structure CartanCone (J : Subgroup G) (ι : Type) [Fintype ι] where
  K : Subgroup G
  large : IsCompact (K : Set G)
  compact : IsCompact (J : Set G)
  op : IsOpen (J : Set G)
  normal : ∀ k ∈ K, ∀ j ∈ J, k * j * k⁻¹ ∈ J
  diag : (ι → ℕ) → G
  decomp : ∀ g, ∃ d, ∃ u ∈ K, ∃ v ∈ K, g = u * diag d * v
  degree : ∀ a b k, k ∈ K →
    ∃ d, (∑ i, d i) ≤ (∑ i, a i) + (∑ i, b i) ∧
      ∃ u ∈ K, ∃ v ∈ K, diag a * k * diag b = u * diag d * v
  diag_zero : diag 0 = 1
  positive : ∀ a b j, j ∈ J →
    ∃ l ∈ J, ∃ r ∈ J, diag a * j * diag b = l * diag (a+b) * r

namespace CartanCone

variable {J : Subgroup G} {ι : Type} [Fintype ι] (c : CartanCone J ι)

/-- Exhaustive growth filtration on G. -/
def ball (n : ℕ) : Set G :=
  {g | ∃ d ∈ degLE ι n, ∃ u ∈ c.K, ∃ v ∈ c.K, g = u * c.diag d * v}

lemma one_mem (n) : 1 ∈ c.ball n :=
  ⟨0, by simp [degLE], 1, c.K.one_mem, 1, c.K.one_mem, by simp [diag_zero]⟩

lemma mono : Monotone c.ball := by
  rintro _ _ h g ⟨d, hd, hg⟩
  exact ⟨d, le_trans hd h, hg⟩

lemma exists_mem (g : G) : ∃ n, g ∈ c.ball n := by
  obtain ⟨d, hd⟩ := c.decomp g
  exact ⟨_, d, le_refl (∑ i, d i), hd⟩

lemma mul_mem {m n} {g h : G} (hg : g ∈ c.ball m) (hh : h ∈ c.ball n) :
    g * h ∈ c.ball (m+n) := by
  obtain ⟨a, ha, u, hu, v, hv, rfl⟩ := hg
  obtain ⟨b, hb, w, hw, x, hx, rfl⟩ := hh
  obtain ⟨d, hd, s, hs, t, ht, e⟩ := c.degree a b _ (c.K.mul_mem hv hw)
  refine ⟨d, hd.trans (Nat.add_le_add ha hb), _, c.K.mul_mem hu hs, _, c.K.mul_mem ht hx, ?_⟩
  simpa only [mul_assoc] using congrArg (fun y => u * y * x) e

/-- Finite covering of K by translates of J. -/
def IsCover (s : Finset G) : Prop :=
  (∀ u ∈ s, u ∈ c.K) ∧ ∀ k ∈ c.K, ∃ u ∈ s, u⁻¹ * k ∈ J

lemma exists_cover [IsTopologicalGroup G] : ∃ s, c.IsCover s := by
  obtain ⟨s, hs, hc⟩ := c.large.elim_nhds_subcover (fun u => {k | u⁻¹ * k ∈ J}) (fun u _ =>
    (c.op.preimage (continuous_const.mul continuous_id')).mem_nhds
      (show u⁻¹ * u ∈ J from by simp))
  refine ⟨s, hs, fun _ hk => ?_⟩
  obtain ⟨u, hu, e⟩ := Set.mem_iUnion₂.mp (hc hk)
  exact ⟨u, hu, e⟩

variable {H : Type} [Group H] [TopologicalSpace H] {L : Subgroup H} {ι' : Type} [Fintype ι']

/-- Product Cartan cone. -/
def prod (c' : CartanCone L ι') : CartanCone (J.prod L) (ι ⊕ ι') where
  K := c.K.prod c'.K
  large := c.large.prod c'.large
  compact := c.compact.prod c'.compact
  op := c.op.prod c'.op
  normal _ hk _ hj := ⟨c.normal _ hk.1 _ hj.1, c'.normal _ hk.2 _ hj.2⟩
  diag a := (c.diag (a ∘ Sum.inl), c'.diag (a ∘ Sum.inr))
  diag_zero := Prod.ext c.diag_zero c'.diag_zero
  decomp g := by
    obtain ⟨a, u, hu, v, hv, e⟩ := c.decomp g.1
    obtain ⟨a', u', hu', v', hv', e'⟩ := c'.decomp g.2
    exact ⟨Sum.elim a a', (u, u'), ⟨hu, hu'⟩, (v, v'), ⟨hv, hv'⟩, Prod.ext e e'⟩
  degree a b k hk := by
    obtain ⟨d, hd, u, hu, v, hv, e⟩ :=
      c.degree (a ∘ Sum.inl) (b ∘ Sum.inl) k.1 hk.1
    obtain ⟨d', hd', u', hu', v', hv', e'⟩ :=
      c'.degree (a ∘ Sum.inr) (b ∘ Sum.inr) k.2 hk.2
    refine ⟨Sum.elim d d', ?_, (u, u'), ⟨hu, hu'⟩, (v, v'), ⟨hv, hv'⟩, Prod.ext e e'⟩
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, add_add_add_comm]
    exact Nat.add_le_add hd hd'
  positive a b j hj := by
    obtain ⟨u, hu, v, hv, e⟩ :=
      c.positive (a ∘ Sum.inl) (b ∘ Sum.inl) j.1 hj.1
    obtain ⟨u', hu', v', hv', e'⟩ :=
      c'.positive (a ∘ Sum.inr) (b ∘ Sum.inr) j.2 hj.2
    exact ⟨(u, u'), ⟨hu, hu'⟩, (v, v'), ⟨hv, hv'⟩, Prod.ext e e'⟩

end CartanCone
end OAI.RepresentationTheory.Langlands

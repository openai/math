module

public import OAI.Topology.Langlands.CompactOpen

/-!
# Vanishing on cosets

Consider a distribution on a second-countable locally profinite group G.
More elementarily, let D(K,x) express that the distribution is nonzero on
(testing against the indicator of) the compact-open coset xK; each such
nonzero coset contains some nonzero coset of any smaller open subgroup.
We give a vanishing criterion directly in terms of these cosets. If each x
has a symmetry forcing xK to give zero, for all K invariant under a certain
automorphism depending on x, one might worry this gives no information for
a coset which cannot be *partitioned* into such neighbourhoods.

The following criterion suffices for the two Gelfand-Kazhdan applications.
The automorphism may be the inner automorphism of an element in a compact
subgroup, or an involution differing by an inner automorphism from a fixed
automorphism. There are then **countably** many cofinal families of K such
that each x gives zero for all K from at least one of the families. Starting
from any nonzero coset, we'd be able to find nested nonzero cosets, using each
family in turn, and reach a contradiction by taking a point in the intersection.
-/

public section

open Filter Set TopologicalSpace Topology

namespace OAI.RepresentationTheory.Langlands.GK

open Topology.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

theorem vanish_of_countable {ι : Type*} [Countable ι] (F : ι → Subgroup G → Prop)
    (hF : ∀ i L, IsCO L → ∃ K, IsCO K ∧ K ≤ L ∧ F i K)
    (D : Subgroup G → G → Prop)
    (hcos : ∀ K, IsCO K → ∀ x, D K x → ∀ k ∈ K, D K (x*k))
    (hsub : ∀ L, IsCO L → ∀ x, D L x → ∀ K, IsCO K → K ≤ L → ∃ l ∈ L, D K (x*l))
    (hbad : ∀ x, ∃ i, ∀ K, IsCO K → F i K → ¬ D K x) :
    ∀ K, IsCO K → ∀ x, ¬ D K x := by
  intro K hK x hx
  have : Nonempty ι := (hbad x).nonempty
  obtain ⟨e,he⟩ := exists_surjective_nat ι
  let C := {p : Subgroup G × G // IsCO p.1 ∧ D p.1 p.2}
  let S (c : C) : Set G := (c.val.2 * ·) '' (c.val.1 : Set G)
  have hc (c : C) : IsCompact (S c) :=
    c.property.1.isCompact.image (continuous_const.mul continuous_id)
  have step (i : ι) (c : C) : ∃ c' : C, F i c'.val.1 ∧ S c' ⊆ S c := by
    obtain ⟨U,hU,hUc,hi⟩ := hF i _ c.property.1
    obtain ⟨l,hl,hd⟩ := hsub _ c.property.1 _ c.property.2 _ hU hUc
    refine ⟨⟨(_, _), hU, hd⟩, hi, ?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨l*u, c.val.1.mul_mem hl (hUc hu), (mul_assoc _ _ _).symm⟩
  choose nextC hn hs using step
  let cs : ℕ → C := Nat.rec ⟨(K,x),hK,hx⟩ fun n => nextC (e n)
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => S (cs n)) (fun n => hs (e n) (cs n))
    (fun n => ⟨_,1,(cs n).val.1.one_mem,rfl⟩) (hc (cs 0)) (fun n => (hc (cs n)).isClosed)
  obtain ⟨i, hi⟩ := hbad y
  obtain ⟨n,rfl⟩ := he i
  apply hi _ (cs (n+1)).property.1 (hn _ _)
  obtain ⟨l,hl,rfl⟩ := mem_iInter.mp hy (n+1)
  exact hcos _ (cs (n+1)).property.1 _ (cs (n+1)).property.2 l hl

private theorem vanish_of_cover {T : Type*} [TopologicalSpace T] [SecondCountableTopology T]
    (F : T → Subgroup G → Prop)
    (D : Subgroup G → G → Prop)
    (hcos : ∀ K, IsCO K → ∀ x, D K x → ∀ k ∈ K, D K (x*k))
    (hsub : ∀ L, IsCO L → ∀ x, D L x → ∀ K, IsCO K → K ≤ L → ∃ l ∈ L, D K (x*l))
    (hbad : ∀ x, ∃ t, (∀ K, IsCO K → F t K → ¬ D K x) ∧
      ∃ U, IsOpen U ∧ t ∈ U ∧
        ∀ L, IsCO L → ∃ K, IsCO K ∧ K ≤ L ∧ ∀ s ∈ U, F s K) :
    ∀ K, IsCO K → ∀ x, ¬ D K x := by
  choose t ht U hopen htu hU using hbad
  obtain ⟨S,hS,he⟩ := isOpen_iUnion_countable U hopen
  have := hS.to_subtype
  apply vanish_of_countable (fun i : S => fun K => ∀ s ∈ U i, F s K)
    (fun i => hU i) D hcos hsub
  intro x
  have : t x ∈ ⋃ i ∈ S, U i := he ▸ mem_iUnion.mpr ⟨x,htu x⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp this
  obtain ⟨hi,hix⟩ := mem_iUnion.mp hi
  exact ⟨⟨i,hi⟩, fun K hK hk => ht x K hK (hk _ hix)⟩

variable [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

private theorem invol_near (α : G →* G) (hc : Continuous α) (hi : Function.Involutive α) :
    ∃ U, IsOpen U ∧ (1:G) ∈ U ∧ ∀ L, IsCO L →
      ∃ K, IsCO K ∧ K ≤ L ∧ ∀ b ∈ U, ∀ x, x ∈ K ↔ b * α x * b⁻¹ ∈ K := by
  obtain ⟨T,hT,-⟩ := exists_isCO_le (s := (univ : Set G)) univ_mem
  refine ⟨(T : Set G) ∩ α ⁻¹' (T : Set G), hT.isOpen.inter (hT.isOpen.preimage hc),
    ⟨T.one_mem, show α 1 ∈ T by rw [map_one]; exact T.one_mem⟩, ?_⟩
  intro L hL
  obtain ⟨R,hR,hRL,hn⟩ := exists_isCO_normalized hT.isCompact hL.mem_nhds
  refine ⟨R ⊓ R.comap α, ⟨?_, ?_⟩, fun _ hx => hRL hx.1, ?_⟩
  · exact hR.isCompact.inter_right (hR.isClosed.preimage hc)
  · exact hR.isOpen.inter (hR.isOpen.preimage hc)
  · intro b hb x
    change (x ∈ R ∧ α x ∈ R) ↔ (_ ∈ R ∧ α _ ∈ R)
    rw [map_mul, map_mul, hi x, map_inv]
    rw [← (Subgroup.mem_normalizer_iff.mp (hn hb.1) (α x)),
      ← (Subgroup.mem_normalizer_iff.mp (hn (show α b ∈ T from hb.2)) x)]
    exact and_comm

/-- Vanishing criterion for nonzero-coset predicates. Either the chosen symmetry
is inner by an element in a compact subgroup, or an involution obtained from
`θ` by composing with an inner automorphism. -/
theorem vanish [SecondCountableTopology G] (θ : G →* G) (hc : Continuous θ)
    (D : Subgroup G → G → Prop)
    (hcos : ∀ K, IsCO K → ∀ x, D K x → ∀ k ∈ K, D K (x*k))
    (hsub : ∀ L, IsCO L → ∀ x, D L x → ∀ K, IsCO K → K ≤ L → ∃ l ∈ L, D K (x*l))
    (hbad : ∀ x,
      (∃ (u : G) (H : Subgroup G), IsCompact (H : Set G) ∧ u ∈ H ∧
        ∀ K, IsCO K → (∀ y, y ∈ K ↔ u * y * u⁻¹ ∈ K) → ¬ D K x) ∨
      (∃ a : G, Function.Involutive (fun y => a * θ y * a⁻¹) ∧
        ∀ K, IsCO K → (∀ y, y ∈ K ↔ a * θ y * a⁻¹ ∈ K) → ¬ D K x)) :
    ∀ K, IsCO K → ∀ x, ¬ D K x := by
  let twist (t : Bool × G) (y : G) := t.2 * (if t.1 then θ y else y) * t.2⁻¹
  apply vanish_of_cover (fun t K => ∀ y, y ∈ K ↔ twist t y ∈ K) D hcos hsub
  intro x
  rcases hbad x with ⟨u,H,hH,hu,h⟩ | ⟨a,hi,h⟩
  · obtain ⟨T,hT,hHT⟩ := exists_isCO_ge hH
    refine ⟨(false,u), h, {false} ×ˢ (T : Set G), (isOpen_discrete _).prod hT.isOpen,
      ⟨rfl,hHT hu⟩, ?_⟩
    intro L hL
    obtain ⟨K,hK,hKL,hn⟩ := exists_isCO_normalized hT.isCompact hL.mem_nhds
    refine ⟨K,hK,hKL,?_⟩
    rintro ⟨b,g⟩ ⟨hb,hg⟩
    change b = false at hb
    subst b
    exact Subgroup.mem_normalizer_iff.mp (hn hg)
  · let α := (MulAut.conj a).toMonoidHom.comp θ
    obtain ⟨U,ho,hu,hU⟩ := invol_near α ((continuous_const.mul hc).mul continuous_const) hi
    refine ⟨(true,a), h, {true} ×ˢ ((· * a⁻¹) ⁻¹' U), (isOpen_discrete _).prod
      (ho.preimage (continuous_id.mul continuous_const)), ⟨rfl,?_⟩, ?_⟩
    · change a * a⁻¹ ∈ U; simpa
    intro L hL
    obtain ⟨K,hK,hKL,h⟩ := hU L hL
    refine ⟨K,hK,hKL,?_⟩
    rintro ⟨b,g⟩ ⟨hb,hg⟩ y
    change b = true at hb
    subst b
    change y ∈ K ↔ g * θ y * g⁻¹ ∈ K
    simpa [α, MulAut.conj_apply, mul_assoc] using h (g * a⁻¹) hg y

end OAI.RepresentationTheory.Langlands.GK

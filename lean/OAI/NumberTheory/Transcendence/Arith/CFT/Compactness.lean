module

public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.GroupTheory.Commutator.Basic

/-! # A compactness principle for abelian quotients -/

public section

namespace OAI.NumberTheory.Transcendence.Arith.CFT
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

lemma solve_mod_abelian {D : Subgroup G} (hd : IsClosed (D : Set G))
    (hab : commutator G ≤ D)
    {X I : Type*} [TopologicalSpace X] [CompactSpace X]
    (F : I → X → G) (hc : ∀ i, Continuous (F i))
    (h : ∀ (A : Type u) [CommGroup A] [TopologicalSpace A] [DiscreteTopology A]
      [Finite A] (χ : G →* A),
      Continuous χ → D ≤ χ.ker → ∃ x, ∀ i, χ (F i x) = 1) :
    ∃ x, ∀ i, F i x ∈ D := by
  let E (N : OpenNormalSubgroup G) := D ⊔ N.toSubgroup
  let S (N : OpenNormalSubgroup G) : Set X := {x | ∀ i, F i x ∈ E N}
  have op (N) : IsOpen (E N : Set G) :=
    (E N).isOpen_of_mem_nhds (Filter.mem_of_superset
      (N.isOpen'.mem_nhds (N.toSubgroup.one_mem))
      (SetLike.coe_subset_coe.mpr (show N.toSubgroup ≤ E N from le_sup_right)))
  have cl (N) : IsClosed (S N) := by
    unfold S
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun i => ((E N).isClosed_of_isOpen (op N)).preimage (hc i))
  have ne (N) : (S N).Nonempty := by
    have ab := hab.trans (show D ≤ E N from le_sup_left)
    have := Subgroup.Normal.of_commutator_le G ab
    have := Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr ab
    let : CommGroup (G ⧸ E N) := { mul_comm := mul_comm' }
    have := QuotientGroup.discreteTopology_iff.mpr (op N)
    have : Finite (G ⧸ E N) := finite_of_compact_of_discrete
    obtain ⟨x, hx⟩ := h _ (QuotientGroup.mk' (E N)) QuotientGroup.continuous_mk (by
      rw [QuotientGroup.ker_mk']; exact le_sup_left)
    exact ⟨x, fun i => (QuotientGroup.eq_one_iff _).mp (hx i)⟩
  have : Nonempty (OpenNormalSubgroup G) := by
    obtain ⟨N, -⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (G := G) isOpen_univ trivial
    exact ⟨N⟩
  have mon : Monotone S := by
    intro A B hab x hx i
    exact (show E A ≤ E B from sup_le_sup le_rfl (show A.toSubgroup ≤ B.toSubgroup from hab)) (hx i)
  obtain ⟨x, hx⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
      (fun A B => ⟨A ⊓ B, mon inf_le_left, mon inf_le_right⟩) ne
      (fun N => (cl N).isCompact) cl
  refine ⟨x, fun i => ?_⟩
  by_contra hn
  have ho : IsOpen {z | F i x * z⁻¹ ∉ D} :=
    hd.isOpen_compl.preimage (continuous_const.mul continuous_inv)
  obtain ⟨N, hN⟩ :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho (by simpa)
  obtain ⟨y, hy, z, hz, e⟩ := Subgroup.mem_sup_of_normal_right.mp (Set.mem_iInter.mp hx N i)
  exact hN hz (show F i x * z⁻¹ ∈ D by simpa [← e])

lemma mem_of_mod_abelian {D : Subgroup G} (hd : IsClosed (D : Set G))
    (hab : commutator G ≤ D) (g : G)
    (h : ∀ (A : Type u) [CommGroup A] [TopologicalSpace A] [DiscreteTopology A]
      [Finite A] (χ : G →* A), Continuous χ → D ≤ χ.ker → χ g = 1) :
    g ∈ D := by
  obtain ⟨_, hx⟩ := solve_mod_abelian hd hab (fun (_ _ : Unit) => g)
    (fun _ => continuous_const) (fun A _ _ _ _ χ hc hk => ⟨(), fun _ => h A χ hc hk⟩)
  exact hx ()

end OAI.NumberTheory.Transcendence.Arith.CFT

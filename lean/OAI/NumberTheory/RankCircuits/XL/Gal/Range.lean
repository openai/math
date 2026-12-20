module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Packet
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North


open Filter Topology IntermediateField

variable {p : Nat.Primes}

/-- Krasner neighborhood (here by infinite Galois correspondence). -/
lemma near_field (x : QL p) :
    ∀ᶠ y in 𝓝 x, ∀ E : IntermediateField ℚ_[p] (QL p), y ∈ E → x ∈ E := by
  have h : ∀ᶠ y in 𝓝 x, ∀ z ∈ Set.range (fun g : GLoc p => g x),
      ‖z - y‖ = ‖x - y‖ → z = x := by
    rw [((locally_eval ℚ_[p] x).range_finite).eventually_all]
    intro z _
    by_cases hz : z = x
    · exact Eventually.of_forall fun _ _ => hz
    have hn : ‖x - x‖ < ‖z - x‖ := by simpa [sub_eq_zero] using hz
    filter_upwards [((continuous_const.sub continuous_id').norm.continuousAt).eventually_lt
      ((continuous_const.sub continuous_id').norm.continuousAt) hn] with y hy
    exact fun he => (hy.ne he.symm).elim
  filter_upwards [h] with y hy
  intro E he
  rw [← InfiniteGalois.fixedField_fixingSubgroup E, mem_fixedField_iff]
  intro g hg
  apply hy (g x) ⟨g, rfl⟩
  simpa only [map_sub, (E.mem_fixingSubgroup_iff g).mp hg y he] using norm_gloc g (x - y)

lemma ql_field_closed (E : IntermediateField ℚ_[p] (QL p)) : IsClosed (E : Set (QL p)) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨y, hy, he⟩ := mem_closure_iff_nhds.mp hx _ (near_field x)
  exact hy E he

lemma ql_patch {X : Type*} [TopologicalSpace X] [Nonempty X] [BaireSpace X] [CompactSpace X]
    {ι : Type*} [Finite ι] {f : X → ι → QL p} (hf : Continuous f) :
    ∃ S : Set (QL p), S.Finite ∧
      (interior {x | ∀ i, f x i ∈ adjoin ℚ_[p] S}).Nonempty := by
  obtain ⟨d, hd, h⟩ := (isCompact_range hf).isSeparable
  have := hd.to_subtype
  let cover (y : d) := {x | ∀ i, f x i ∈ adjoin ℚ_[p] (Set.range y.val)}
  have closed (y : d) : IsClosed (cover y) := by
    simp only [cover, Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      (ql_field_closed _).preimage ((continuous_apply i).comp hf)
  have all : ⋃ y, cover y = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    have hv : ∀ᶠ y in 𝓝 (f x), ∀ i, ∀ E : IntermediateField ℚ_[p] (QL p),
        y i ∈ E → f x i ∈ E :=
      eventually_all.mpr fun i =>
        ((continuous_apply i).continuousAt (x := f x)).eventually (near_field (f x i))
    obtain ⟨y, hy, hd⟩ := mem_closure_iff_nhds.mp (h (Set.mem_range_self x)) _ hv
    exact Set.mem_iUnion.mpr ⟨⟨y, hd⟩, fun i => hy i _ (subset_adjoin _ _ (Set.mem_range_self i))⟩
  obtain ⟨y, hy⟩ := nonempty_interior_of_iUnion_of_closed closed all
  exact ⟨Set.range y.val, Set.finite_range _, hy⟩

/-- A continuous representation of a compact group in matrices over the algebraic
closure actually lands in a finite extension. -/
lemma ql_matrix_range {G n : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [BaireSpace G] [CompactSpace G]
    [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n (QL p)) (hc : Continuous ρ) :
    ∃ E : IntermediateField ℚ_[p] (QL p), FiniteDimensional ℚ_[p] E ∧
      ∀ g i j, ρ g i j ∈ E := by
  obtain ⟨S, hS, x, hx⟩ := ql_patch (f := fun g (ij : n×n) => ρ g ij.1 ij.2)
    (continuous_pi fun _ => hc.matrix_elem ..)
  let U := interior {g | ∀ ij : n × n, ρ g ij.1 ij.2 ∈ adjoin ℚ_[p] S}
  let W (u : G) := {g : G | u⁻¹ * g ∈ U}
  have cover : Set.univ ⊆ ⋃ u, W u := by
    refine fun g _ => Set.mem_iUnion.mpr ⟨g*x⁻¹, ?_⟩
    change _ * g ∈ U
    simpa using (show x ∈ U from hx)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W
    (fun _ => isOpen_interior.preimage (continuous_const.mul continuous_id)) cover
  let T := S ∪ Set.range (fun k : t × n × n => ρ k.1 k.2.1 k.2.2)
  have : Finite T := hS.union (Set.finite_range _)
  refine ⟨adjoin ℚ_[p] T, finiteDimensional_adjoin (fun _ _ =>
    Algebra.IsIntegral.isIntegral _), fun g i j => ?_⟩
  obtain ⟨u, hu, h⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ g))
  change u⁻¹ * g ∈ U at h
  rw [← mul_inv_cancel_left u g, map_mul, Matrix.mul_apply]
  refine sum_mem fun k _ => mul_mem ?_ ?_
  · exact subset_adjoin _ _ (Or.inr ⟨(⟨u, hu⟩, i, k), rfl⟩)
  · exact adjoin.mono ℚ_[p] S T Set.subset_union_left (interior_subset h (k,j))

end OAI.NumberTheory.RankCircuits.XL.Gal

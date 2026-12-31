module

public import OAI.NumberTheory.Langlands.LocalWeil.LocalMap
public import Mathlib.GroupTheory.Index
import OAI.NumberTheory.Langlands.LocalFieldFinite
import OAI.NumberTheory.Langlands.ClosureHom.OfIntermediate
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Finite-index subgroups of the local Weil group
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalWeil

open Filter Topology

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  (S : Subgroup (LocalWeil K)) [S.FiniteIndex] (hS : IsOpen (S : Set (LocalWeil K)))

include hS

private theorem contains_preimage :
    ∃ V ∈ 𝓝 (1 : AbsGal K), ∀ w, toGalois K w ∈ V → w ∈ S := by
  have hn := hS.mem_nhds S.one_mem
  rw [(isClosedEmbedding_toGalois_degree K).isInducing.nhds_eq_comap] at hn
  simp only [map_one] at hn
  obtain ⟨U, hU, hUS⟩ := mem_comap.mp hn
  obtain ⟨Y, hY, Z, hZ, hU'⟩ := mem_nhds_prod_iff.mp hU
  obtain ⟨Y', hsub, hopen, h1⟩ := mem_nhds_iff.mp hY
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hopen h1
  let T := N.toSubgroup.comap (toGalois K).toMonoidHom
  obtain ⟨a, ha⟩ := surjective_degree K (.ofAdd 1)
  have : N.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : T.FiniteIndex := by
    unfold T
    constructor
    rw [Subgroup.index_comap]
    exact Subgroup.FiniteIndex.index_ne_zero
  obtain ⟨n, hn', _, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := S ⊓ T)
    Subgroup.FiniteIndex.index_ne_zero a
  have : NeZero n := ⟨hn'.ne'⟩
  let d (σ : AbsGal K) := ZHat.toZMod n (AbsGal.degree K σ).toAdd
  have hd : Continuous d := (ZHat.continuous_toZMod n).comp (AbsGal.degree K).continuous
  refine ⟨(N : Set (AbsGal K)) ∩ (d ⁻¹' {0}), inter_mem (N.isOpen.mem_nhds N.one_mem)
    ((isOpen_discrete _ |>.preimage hd).mem_nhds (by simp [d])), ?_⟩
  intro w hw
  have he : d (toGalois K w) = 0 := hw.2
  unfold d at he
  rw [degree_toGalois, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at he
  obtain ⟨m, hm'⟩ := he
  have hv : w / (a ^ n) ^ m ∈ T := T.div_mem hw.1 (T.zpow_mem hm.2 _)
  have hh : degree K (w / (a ^ n) ^ m) = 1 := by
    apply Multiplicative.toAdd.injective
    simp [ha, hm', mul_comm m]
  have : w / (a ^ n) ^ m ∈ S :=
    hUS (hU' ⟨hsub (hN hv), by simpa only [hh] using mem_of_mem_nhds hZ⟩)
  simpa using S.mul_mem this (S.zpow_mem hm.1 m)

/-- The subgroup is cut out on the Galois group. -/
theorem exists_comap_toGalois :
    ∃ U : OpenSubgroup (AbsGal K), U.toSubgroup.comap (toGalois K).toMonoidHom = S := by
  obtain ⟨V, hV, hS⟩ := contains_preimage S hS
  obtain ⟨_, hsub, hopen, h1⟩ := mem_nhds_iff.mp hV
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hopen h1
  let U := S.map (toGalois K).toMonoidHom ⊔ N.toSubgroup
  refine ⟨⟨U, U.isOpen_of_mem_nhds (mem_of_superset (N.isOpen.mem_nhds N.one_mem)
    (show N.toSubgroup ≤ U from le_sup_right))⟩, ?_⟩
  refine le_antisymm ?_ (Subgroup.map_le_iff_le_comap.mp le_sup_left)
  intro w hw
  change toGalois K w ∈ U at hw
  obtain ⟨_, ⟨x, hx, rfl⟩, z, hz, e⟩ := Subgroup.mem_sup_of_normal_right.mp hw
  change toGalois K x * z = _ at e
  have : x⁻¹ * w ∈ S := by
    apply hS
    rw [map_mul, map_inv, ← e, inv_mul_cancel_left]
    exact hsub (hN hz)
  simpa using S.mul_mem hx this

/-- Every finite-index open subgroup is a local Weil group from a field extension. -/
theorem exists_range_map :
    ∃ (L : Type) (_ : NontriviallyNormedField L) (_ : LocalFld L)
      (_ : IsUltrametricDist L) (f : ClosureHom K L) (hf : Continuous f.base),
        (map f hf).toMonoidHom.range = S := by
  obtain ⟨U, hU⟩ := exists_comap_toGalois S hS
  let E := IntermediateField.fixedField U.toSubgroup
  have he : E.fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨_, U.isClosed⟩
  have : FiniteDimensional K E := by
    rw [← InfiniteGalois.isOpen_iff_finite, he]
    exact U.isOpen
  refine ⟨E, inferInstance, inferInstance, inferInstance,
    .ofIntermediate E, continuous_algebraMap K E, ?_⟩
  erw [range_map, ClosureHom.ofIntermediate_range, he]
  exact hU

end OAI.NumberTheory.Langlands.LocalWeil

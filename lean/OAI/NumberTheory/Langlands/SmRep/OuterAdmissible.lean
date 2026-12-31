module

public import OAI.NumberTheory.Langlands.SmRep.Tensor
public import OAI.NumberTheory.Langlands.SmRep.Admissible
import Mathlib.RingTheory.Flat.Basic

/-!
# Fixed vectors and admissibility of external tensor products
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

open Topology.Langlands

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

open scoped TensorProduct

section

variable (π : SmRep G) (σ : SmRep H) {K : Subgroup G} {L : Subgroup H}

lemma outer_fixed_tmul {x : π} {y : σ} (hx : x ∈ π.fixed K) (hy : y ∈ σ.fixed L) :
    x ⊗ₜ[ℂ] y ∈ (π.outer σ).fixed (K.prod L) := by
  intro g hg
  rw [outer_ρ_tmul, hx _ hg.1, hy _ hg.2]

def outerFixed (K : Subgroup G) (L : Subgroup H) :
    (π.fixed K) ⊗[ℂ] (σ.fixed L) →ₗ[ℂ] (π.outer σ).fixed (K.prod L) :=
  (TensorProduct.map (π.fixed K).subtype (σ.fixed L).subtype).codRestrict _ (by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul x y => rw [TensorProduct.map_tmul]; exact π.outer_fixed_tmul σ x.property y.property
    | add _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb)

@[simp] lemma outerFixed_tmul (x : π.fixed K) (y : σ.fixed L) :
    (π.outerFixed σ K L (x ⊗ₜ[ℂ] y)).val = x.val ⊗ₜ[ℂ] y.val :=
  TensorProduct.map_tmul (π.fixed K).subtype (σ.fixed L).subtype x y

lemma outerFixed_injective :
    Function.Injective (π.outerFixed σ K L) :=
  fun _ _ h => TensorProduct.map_injective_of_flat_flat (π.fixed K).subtype (σ.fixed L).subtype
    Subtype.val_injective Subtype.val_injective (congrArg Subtype.val h)

variable [IsTopologicalGroup G] [IsTopologicalGroup H]
variable (hK : IsCompact (K : Set G)) (hL : IsCompact (L : Set H))
include hK hL

lemma outer_avg_tmul (x : π) (y : σ) :
    (π.outer σ).avg (K.prod L) (x ⊗ₜ[ℂ] y) = π.avg K x ⊗ₜ[ℂ] σ.avg L y := by
  have hc : IsCompact (K.prod L : Set (G × H)) := hK.prod hL
  let e := (π.outer σ).avg (K.prod L)
  calc
    _ = e (π.avg K x ⊗ₜ[ℂ] y) := by
      symm
      refine π.test_avg hK (e.comp (π.outerInl σ y).toLinearMap) x ?_
      intro k hk
      have he := (π.outer σ).avg_ρ hc (k := (k,1)) ⟨hk,L.one_mem⟩ (x ⊗ₜ[ℂ] y)
      rw [outer_ρ_tmul, ρ_one] at he; exact he
    _ = e (π.avg K x ⊗ₜ[ℂ] σ.avg L y) := by
      symm
      refine σ.test_avg hL (e.comp (π.outerInr σ (π.avg K x)).toLinearMap) y ?_
      intro k hk
      have he := (π.outer σ).avg_ρ hc (k := (1,k)) ⟨K.one_mem,hk⟩ (π.avg K x ⊗ₜ[ℂ] y)
      rw [outer_ρ_tmul, ρ_one] at he; exact he
    _ = _ := (π.outer σ).avg_fixed hc
      (π.outer_fixed_tmul σ (π.avg_mem hK x) (σ.avg_mem hL y))

lemma outerFixed_surjective : Function.Surjective (π.outerFixed σ K L) := by
  have hc : IsCompact (K.prod L : Set (G × H)) := hK.prod hL
  have aux (t : π.outer σ) :
      ∃ z, (π.outerFixed σ K L z).val = (π.outer σ).avg (K.prod L) t := by
    induction t using TensorProduct.inductionOn with
    | add _ _ ha hb =>
      obtain ⟨a,ha⟩ := ha
      obtain ⟨b,hb⟩ := hb
      exact ⟨a+b,by rw [map_add,map_add,← ha,← hb]; rfl⟩
    | tmul x y =>
      rw [π.outer_avg_tmul σ hK hL]
      exact ⟨_,π.outerFixed_tmul σ ⟨_,π.avg_mem hK x⟩ ⟨_,σ.avg_mem hL y⟩⟩
  intro t
  obtain ⟨z,hz⟩ := aux t
  exact ⟨z,Subtype.ext (hz.trans ((π.outer σ).avg_fixed hc t.property))⟩

def outerFixedEquiv (hK : IsCompact (K : Set G)) (hL : IsCompact (L : Set H)) :
    (π.fixed K) ⊗[ℂ] (σ.fixed L) ≃ₗ[ℂ] (π.outer σ).fixed (K.prod L) :=
  .ofBijective _ ⟨π.outerFixed_injective σ, π.outerFixed_surjective σ hK hL⟩

lemma finrank_outer_fixed :
    Module.finrank ℂ ((π.outer σ).fixed (K.prod L)) =
      Module.finrank ℂ (π.fixed K) * Module.finrank ℂ (σ.fixed L) := by
  rw [← (π.outerFixedEquiv σ hK hL).finrank_eq]
  exact Module.finrank_tensorProduct

end

variable {π : SmRep G} {σ : SmRep H}

lemma Admissible.of_outer_left [IsTopologicalGroup H] (h : (π.outer σ).Admissible)
    (hn : Nontrivial σ) : π.Admissible := by
  obtain ⟨y,hy⟩ := exists_ne (0 : σ)
  intro K hK
  have := h (K.prod (σ.stabilizer y)) (hK.prod (σ.isOpen_stabilizer y))
  let i : π.fixed K →ₗ[ℂ] (π.outer σ).fixed (K.prod (σ.stabilizer y)) :=
    (π.outerInl σ y).toLinearMap.restrict fun _ hx => π.outer_fixed_tmul σ hx (fun _ hg => hg)
  exact Module.Finite.of_injective i
    (fun _ _ e => Subtype.ext (π.outerInl_injective σ hy (congrArg Subtype.val e)))

lemma Admissible.of_outer_right [IsTopologicalGroup G] (h : (π.outer σ).Admissible)
    (hn : Nontrivial π) : σ.Admissible := by
  obtain ⟨x,hx⟩ := exists_ne (0 : π)
  intro L hL
  have := h ((π.stabilizer x).prod L) ((π.isOpen_stabilizer x).prod hL)
  let i : σ.fixed L →ₗ[ℂ] (π.outer σ).fixed ((π.stabilizer x).prod L) :=
    (π.outerInr σ x).toLinearMap.restrict fun _ hy => π.outer_fixed_tmul σ (fun _ hg => hg) hy
  exact Module.Finite.of_injective i
    (fun _ _ e => Subtype.ext (π.outerInr_injective σ hx (congrArg Subtype.val e)))

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
variable [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]

lemma exists_isCO_prod_le {s : Set (G × H)} (hs : s ∈ 𝓝 1) :
    ∃ (K : Subgroup G) (L : Subgroup H), IsCO K ∧ IsCO L ∧ (K.prod L : Set (G × H)) ⊆ s := by
  obtain ⟨_,hu,_,hv,h⟩ := (mem_nhds_prod_iff (x := 1) (y := 1)).mp hs
  obtain ⟨K,hK,hK'⟩ := exists_isCO_le hu
  obtain ⟨L,hL,hL'⟩ := exists_isCO_le hv
  exact ⟨K,L,hK,hL,fun _ hx => h ⟨hK' hx.1,hL' hx.2⟩⟩

lemma exists_isCO_prod_fixed (τ : SmRep (G × H)) (x : τ) :
    ∃ (K : Subgroup G) (L : Subgroup H), IsCO K ∧ IsCO L ∧ x ∈ τ.fixed (K.prod L) := by
  obtain ⟨K,L,hK,hL,h⟩ := exists_isCO_prod_le (τ.smooth x)
  exact ⟨K,L,hK,hL,fun _ hg => h hg⟩

lemma Admissible.outer (hp : π.Admissible) (hs : σ.Admissible) :
    (π.outer σ).Admissible := by
  apply of_basis
  intro _ h
  obtain ⟨K,L,hK,hL,h'⟩ := exists_isCO_prod_le h
  have := hp K hK.isOpen
  have := hs L hL.isOpen
  exact ⟨_,h',Module.Finite.equiv (π.outerFixedEquiv σ hK.isCompact hL.isCompact)⟩

end OAI.NumberTheory.Langlands.SmRep

module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Basic

/-!
# Finite direct sums of Artin representations

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

/-- Block-trace with a resolution of the identity. -/
lemma trace_sum_of_resolution {V : Type} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (f : Module.End k V) {ι : Type} [Fintype ι] {W : ι → Type}
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] [∀ i, Module.Finite k (W i)]
    (incl : ∀ i, W i →ₗ[k] V) (proj : ∀ i, V →ₗ[k] W i)
    (h : ∀ v, ∑ i, incl i (proj i v) = v) :
    LinearMap.trace k V f = ∑ i, LinearMap.trace k (W i) (proj i ∘ₗ f ∘ₗ incl i) := by
  have e : f = ∑ i, incl i ∘ₗ proj i ∘ₗ f :=
    (LinearMap.ext fun v => by rw [LinearMap.sum_apply]; exact h (f v)).symm
  conv => lhs; rw [e, map_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc])

open scoped DirectSum Topology
open Filter

variable [IsTopologicalGroup G] {ι : Type}

@[implicit_reducible]
def directSum [Finite ι] (R : ι → Artin k G) : Artin k G where
  V := ⨁ i, (R i).V
  ρ := Representation.directSum fun i => (R i).ρ
  isOpen_ker := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    filter_upwards [eventually_all.mpr (fun i => (R i).eventually_one)] with g hg
    apply LinearMap.ext
    intro x
    ext i
    change DirectSum.lmap (fun i => (R i).ρ g) x i = x i
    rw [DirectSum.lmap_apply, hg]; rfl


@[simp] theorem character_directSum [Fintype ι] (R : ι → Artin k G) :
    (directSum R).character = ∑ i, (R i).character := by
  classical
  funext g
  rw [Finset.sum_apply]
  let V := fun i => (R i).V
  change LinearMap.trace k (⨁ i, V i) (DirectSum.lmap (fun i => (R i).ρ g)) = _
  rw [trace_sum_of_resolution _ (DirectSum.lof k ι V) (DirectSum.component k ι V)
    (fun v => DirectSum.sum_univ_of v)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [character_apply]
  refine congrArg (LinearMap.trace k (V i)) (LinearMap.ext fun v => ?_)
  simp

/-- Sum of `n` copies. -/
@[implicit_reducible] def copies (n : ℕ) : Artin k G :=
  directSum (fun _ : Fin n => A)

@[simp] theorem character_copies (n : ℕ) :
    (A.copies n).character = n • A.character := by
  rw [copies, character_directSum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]

/-- Direct sum over a finite set. -/
@[implicit_reducible] def sumOver (s : Finset ι) (R : ι → Artin k G) : Artin k G :=
  directSum (fun i : s => R i)

@[simp] theorem character_sumOver (s : Finset ι) (R : ι → Artin k G) :
    (sumOver s R).character = ∑ i ∈ s, (R i).character := by
  rw [sumOver, character_directSum, ← Finset.sum_coe_sort s]


end Artin

end OAI.NumberTheory.Transcendence

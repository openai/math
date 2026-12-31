module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import OAI.NumberTheory.Langlands.SplitFinite
public import OAI.NumberTheory.Langlands.Length.SbDist

/-!
# Addition of lengths across blocks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z W : C} {ι κ : Type*}


namespace Split

open Finset

variable {G : Type*} [AddCommMonoid G] [PartialOrder G] (ℓ : Length C G)
variable {S : Split X ι} {A : Sb X}

namespace Stable

theorem len_part_finset (ha : S.Stable A) (u : Finset ι) :
    ℓ.sb (A ⊓ S.part u) = ∑ i ∈ u, ℓ.sb (A ⊓ S.block i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    rw [coe_insert, ← Set.singleton_union, ha.part_union, sum_insert hi, ← ih, block,
      ← ℓ.modular, inf_inf_inf_comm, ← part_inter]
    simp [Set.disjoint_iff_inter_eq_empty.mp
      (Set.disjoint_singleton_left.mpr (show i ∉ (u : Set ι) from hi))]

theorem len_eq [Fintype ι] (ha : S.Stable A) :
    ℓ.sb A = ∑ i, ℓ.sb (A ⊓ S.block i) := by simpa using ha.len_part_finset ℓ univ

end Stable

variable (S)

theorem len_part_finset (u : Finset ι) :
    ℓ.sb (S.part u) = ∑ i ∈ u, ℓ.sb (S.block i) := by
  simpa using S.stable_top.len_part_finset ℓ u

variable [Fintype ι]

theorem len_eq : ℓ X = ∑ i, ℓ.sb (S.block i) := by simpa using S.stable_top.len_eq ℓ

theorem len_mix (U : ι → Sb X) :
    ℓ.sb (S.mix U) = ∑ i, ℓ.sb (U i ⊓ S.block i) := by
  rw [(S.stable_mix U).len_eq]
  simp

variable {S}

theorem Stable.sbDist (ℓ : Length C ℝ) {B : Sb X} (ha : S.Stable A) (hb : S.Stable B) :
    ℓ.sbDist A B = ∑ i, ℓ.sbDist (A ⊓ S.block i) (B ⊓ S.block i) := by
  simp only [Length.sbDist]
  rw [(ha.sup hb).len_eq, (ha.inf hb).len_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [block, ha.part_sup hb, inf_inf_inf_comm A _ B, inf_idem]

theorem sbDist_mix (ℓ : Length C ℝ) (S : Split X ι) (U V : ι → Sb X) :
    ℓ.sbDist (S.mix U) (S.mix V) =
      ∑ i, ℓ.sbDist (U i ⊓ S.block i) (V i ⊓ S.block i) := by
  simpa using (S.stable_mix U).sbDist ℓ (S.stable_mix V)

end Split
end OAI.NumberTheory.Langlands

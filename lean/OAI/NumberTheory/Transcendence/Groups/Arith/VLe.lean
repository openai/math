module

public import Mathlib.GroupTheory.Commensurable

/-!
# API for virtual inclusion

We write `VLe H K` if H ∩ K has finite index in H (so H is virtually
contained in K). Just an abbreviation for nonzero relative index,
i.e. `K.IsFiniteRelIndex H` by `Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero`.

This is a preorder with binary meets and respect for image/preimage. The
associated equivalence relation is `Subgroup.Commensurable`.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Groups

variable {G G' : Type*} [Group G] [Group G']

abbrev VLe (H K : Subgroup G) := K.relIndex H ≠ 0

variable {H K L : Subgroup G}

namespace VLe

open Subgroup

lemma trans (h : VLe H K) (h' : VLe K L) : VLe H L := relIndex_ne_zero_trans h' h

lemma of_le (h : H ≤ K) : VLe H K := by simp [VLe, relIndex_eq_one.mpr h]

lemma trans_le (h : VLe H K) (h' : K ≤ L) : VLe H L := trans h (of_le h')

lemma trans_le' (h : VLe K L) (h' : H ≤ K) : VLe H L := trans (of_le h') h

lemma inf (h : VLe H K) (h' : VLe H L) : VLe H (K ⊓ L) :=
  relIndex_inf_ne_zero h h'

lemma map_iff (f : G →* G') {L : Subgroup G'} : VLe (H.map f) L ↔ VLe H (L.comap f) := by
  rw [VLe, VLe, relIndex_comap]

lemma map (h : VLe H K) (f : G →* G') : VLe (H.map f) (K.map f) :=
  (map_iff f).mpr (h.trans_le (le_comap_map _ _))

lemma comap (h : VLe H K) (f : G' →* G) : VLe (H.comap f) (K.comap f) :=
  relIndex_comap_ne_zero _ h

lemma commensurable (h : VLe H K) (h' : VLe K H) : H.Commensurable K :=
  ⟨isFiniteRelIndex_iff_relIndex_ne_zero.mpr h', isFiniteRelIndex_iff_relIndex_ne_zero.mpr h⟩

lemma commensurable_of_le (h : VLe H K) (h' : K ≤ H) : H.Commensurable K :=
  h.commensurable (of_le h')

lemma iff_finite : VLe H K ↔ Finite (H ⧸ K.subgroupOf H) := by
  rw [VLe, relIndex, ← finiteIndex_iff, finiteIndex_iff_finite_quotient]

lemma finite (h : VLe H K) : Finite (H ⧸ K.subgroupOf H) := iff_finite.mp h

lemma of_finite_range {α : Type*} (f : H → α) (h : (Set.range f).Finite)
    (hf : ∀ x y, f x = f y → x.val⁻¹ * y.val ∈ K) : VLe H K := by
  have := h.to_subtype
  refine iff_finite.mpr (Finite.of_injective
    (fun x => Set.rangeFactorization f x.out) ?_)
  intro x y hxy
  rw [← Quotient.out_eq x, ← Quotient.out_eq y]
  exact QuotientGroup.eq.mpr (hf _ _ (congrArg Subtype.val hxy))

end VLe

lemma _root_.Subgroup.Commensurable.vle (h : H.Commensurable K) : VLe H K :=
  Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mp h.2

lemma _root_.Subgroup.Commensurable.vle' (h : H.Commensurable K) : VLe K H :=
  Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mp h.1

lemma VLe.comm_map (h : H.Commensurable K) (f : G →* G') :
    (H.map f).Commensurable (K.map f) :=
  (h.vle.map f).commensurable (h.vle'.map f)

lemma VLe.comm_comap (h : H.Commensurable K) (f : G' →* G) :
    (H.comap f).Commensurable (K.comap f) :=
  (h.vle.comap f).commensurable (h.vle'.comap f)

end OAI.NumberTheory.Transcendence.Groups

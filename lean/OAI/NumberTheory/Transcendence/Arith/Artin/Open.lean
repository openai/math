module

public import OAI.NumberTheory.Transcendence.Arith.Artin.CoindCharacter

/-!
# Induction from open subgroups

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

variable [IsTopologicalGroup G] [CompactSpace G] {H : Subgroup G}
  (ho : IsOpen (H : Set G)) (W : Artin k H)

/-- Induction from an open subgroup. -/
abbrev fromOpen {H : Subgroup G} (W : Artin k H)
    (ho : IsOpen (H : Set G)) : Artin k G :=
  W.coind H.subtype ho.isOpenMap_subtype_val

variable (k) in
/-- Permutation module of an open subgroup. -/
abbrev perm {H : Subgroup G} (ho : IsOpen (H : Set G)) : Artin k G :=
  (triv k H).fromOpen ho

@[simp] theorem dim_fromOpen :
    (W.fromOpen ho).dim = H.index * W.dim := by
  simpa using W.dim_coind H.subtype ho.isOpenMap_subtype_val H.subtype_injective

@[simp] theorem dim_perm : (perm k ho).dim = H.index := by simp [perm]

theorem pair_fromOpen_left :
    (W.fromOpen ho).pair A = W.pair (A.restrict H) :=
  W.pair_coind_left A H.subtype _ continuous_subtype_val H.subtype_injective

theorem pair_fromOpen_right :
    A.pair (W.fromOpen ho) = (A.restrict H).pair W :=
  W.pair_coind_right A H.subtype _ continuous_subtype_val


variable (k) in
/-- Distinguished coset vector. -/
def permPoint (ho : IsOpen (H : Set G)) : (perm k ho).V :=
  (triv k H).generator H.subtype ho.isOpenMap_subtype_val H.subtype_injective (1 : k)

/-- Equivariant maps from a permutation representation give subgroup invariants. -/
def homPerm : (perm k ho).Hom A ≃ₗ[k] (A.restrict H).ρ.invariants :=
  ((triv k H).homFromCoind A H.subtype ho.isOpenMap_subtype_val
      continuous_subtype_val H.subtype_injective).trans
    (A.restrict H).homTriv

@[simp] theorem homPerm_apply (p : (perm k ho).Hom A) :
    (A.homPerm ho p).val = p (permPoint k ho) := rfl

theorem pair_perm :
    (perm k ho).pair A = Module.finrank k (A.restrict H).ρ.invariants :=
  (A.homPerm ho).finrank_eq

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem invariants_restrict_of_le_ker (h : H ≤ A.ρ.ker) :
    (A.restrict H).ρ.invariants = ⊤ := by
  apply top_unique
  intro x _ g
  exact DFunLike.congr_fun (show A.ρ g = 1 from h g.prop) x

theorem pair_perm_of_le_ker (h : H ≤ A.ρ.ker) :
    (perm k ho).pair A = A.dim := by
  rw [pair_perm, invariants_restrict_of_le_ker A h, finrank_top]
  rfl


open scoped Classical in
theorem character_fromOpen_of_reps {ι : Type} [Fintype ι] (r : ι → G)
    (hr : Function.Bijective (fun i => (r i : G ⧸ H))) (g : G) :
    (W.fromOpen ho).character g =
      ∑ i, if h : (r i)⁻¹ * g * r i ∈ H then W.character ⟨_,h⟩ else 0 := by
  have he : Function.Bijective (fun i => (r i : G ⧸ H.subtype.range)) := by
    rwa [Subgroup.range_subtype]
  erw [fromOpen, W.character_coind_of_reps _ _ H.subtype_injective r he]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  next h =>
    exact H.subtype_injective.extend_apply W.character 0 ⟨_,h⟩
  next h =>
    have : (r i)⁻¹ * g * r i ∉ H.subtype.range := by simpa using h
    exact Function.extend_apply' _ _ _ this

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem fixes_coset_iff (t : G ⧸ H) (g : G) :
    g • t = t ↔ t.out⁻¹ * g * t.out ∈ H := by
  have e : t = g • t ↔
      (t.out : G ⧸ H) = g • (t.out : G ⧸ H) := by
    rw [show (t.out : G ⧸ H) = t from t.out_eq]
  rw [eq_comm, e, mul_assoc]
  exact QuotientGroup.eq


open scoped Classical in
theorem character_fromOpen [Fintype (G ⧸ H)] (g : G) :
    (W.fromOpen ho).character g =
      ∑ t : G ⧸ H, if h : t.out⁻¹ * g * t.out ∈ H then W.character ⟨_,h⟩ else 0 := by
  exact character_fromOpen_of_reps _ _ _ (by
    rw [show (fun t : G ⧸ H => (t.out : G ⧸ H)) = id from funext Quotient.out_eq]
    exact Function.bijective_id) g

theorem character_perm (g : G) :
    (perm k ho).character g = Nat.card {t : G ⧸ H // g • t = t} := by
  classical
  have := H.quotient_finite_of_isOpen ho
  let := Fintype.ofFinite (G ⧸ H)
  rw [perm, character_fromOpen, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [← fixes_coset_iff]


theorem le_ker_fromOpen (N : Subgroup G) [N.Normal] (hn : N ≤ H)
    (hw : N.subgroupOf H ≤ W.ρ.ker) :
    N ≤ (W.fromOpen ho).ρ.ker :=
  W.le_ker_coind _ _ N (fun x hx => ⟨⟨x,hn hx⟩,hw hx,rfl⟩)

theorem le_ker_perm (N : Subgroup G) [N.Normal] (hn : N ≤ H) :
    N ≤ (perm k ho).ρ.ker :=
  le_ker_fromOpen ho _ N hn (fun _ _ => rfl)

/-- Constituents of the permutation representation of an open normal subgroup. -/
theorem mem_constituents_perm [CharZero k] [H.Normal] (i : Irr k G) :
    i ∈ (perm k ho).constituents ↔ H ≤ i.rep.ρ.ker := by
  rw [mem_constituents]
  constructor
  · intro h
    obtain ⟨f,hf⟩ := ((perm k ho).mult_pos_iff _).mp h
    exact (le_ker_perm ho H le_rfl).trans (ker_le_of_injective f hf)
  · intro h
    rw [mult,pair_comm,pair_perm_of_le_ker _ _ h]
    exact i.irred.dim_pos


end Artin

end OAI.NumberTheory.Transcendence

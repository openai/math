module

public import OAI.NumberTheory.Transcendence.Arith.Adele.Ray
import OAI.NumberTheory.Transcendence.Arith.CFT.Lower

/-!
# Relative index form of the ray cardinality

As in `Adele.Ray`, we restrict to the subgroup R of T-ideles. Here
we want an index when the local conditions possibly extend beyond T
(but the latter still clears). This gives the formula in two steps:
a relative index between boxes, and a relative index taking into
account constraints on principal elements.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Idele

open Subgroup Function

variable {K : Type*} [Field K] [NumberField K]

variable (U V : ∀ v : Place K, Subgroup v.Completionˣ)

lemma relIndex_box (B : Set (Place K)) [Fintype B] (h : ∀ v ∉ B, V v ≤ U v) :
    (box U).relIndex (box V) = ∏ v : B, (U v).relIndex (V v) := by
  let f : box V →* (∀ v : B, V v) :=
    { toFun := fun x v => ⟨x.val v,x.2 v⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hs : Surjective f := by
    have hB : B.Finite := Set.toFinite B
    intro y
    refine ⟨⟨packs B hB (fun v => (y v).val), ?_⟩, funext fun v => Subtype.ext ?_⟩
    · intro v
      by_cases hv : v ∈ B
      · rw [packs_of_mem _ _ hv]
        exact (y ⟨v,hv⟩).property
      rw [packs_of_notMem _ _ hv]
      exact one_mem _
    · exact packs_of_mem hB (fun v => (y v).val) v.property
  have he : (box U).subgroupOf (box V) =
      (Subgroup.pi Set.univ fun v : B => (U v).subgroupOf (V v)).comap f := by
    refine Subgroup.ext fun x => ⟨fun h v _ => h v, fun hx v => ?_⟩
    by_cases hv : v ∈ B
    · exact hx ⟨v,hv⟩ trivial
    · exact h v hv (x.2 v)
  rw [relIndex, he, index_comap_of_surjective _ hs, CFT.index_pi_dep]
  rfl

private lemma ray_eq {G : Type*} [CommGroup G] (H R D : Subgroup G) (hc : R ⊔ D = ⊤) :
    H.relIndex (D ⊓ R) * (H ⊓ R ⊔ D).index = H.relIndex R := by
  let M := H ⊓ R
  have h₁ : H.relIndex (D ⊓ R) = M.relIndex (D ⊓ R) := by
    rw [← inf_relIndex_right, ← inf_relIndex_right M]
    congr 1
    dsimp [M]
    ac_rfl
  have h₂ : R ⊔ (M ⊔ D) = ⊤ := top_unique (hc.ge.trans (sup_le_sup_left le_sup_right R))
  have h := relIndex_inf_mul_relIndex M (M ⊔ D) R
  rw [sup_inf_assoc_of_le D (show M ≤ R from inf_le_right),
    relIndex_sup_left, ← h₁, ← relIndex_sup_right R, h₂, relIndex_top_right,
    inf_eq_left.mpr (show M ≤ M ⊔ D from le_sup_left)] at h
  exact h.trans (inf_relIndex_right ..)

lemma Clears.rayIndex {T : Set Nat.Primes} (hc : Clears K T) (H : Subgroup (Idele K)) :
    (H.comap (diag.comp (SUnits K T).subtype)).index *
      (H ⊓ restricted K T ⊔ diag.range).index = H.relIndex (restricted K T) := by
  have he : SUnits K T = (restricted K T).comap diag :=
    Subgroup.ext fun _ => (diag_mem_restricted ..).symm
  rw [index_comap, MonoidHom.range_comp, range_subtype, he, map_comap_eq]
  exact ray_eq _ _ _ hc

end OAI.NumberTheory.Transcendence.Arith.Idele

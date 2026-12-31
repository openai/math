module

public import OAI.NumberTheory.Langlands.WedgeByVector
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Annihilator of a multivector
-/

public section

namespace OAI.NumberTheory.Langlands.exteriorPower
open _root_.exteriorPower

open Module Set Set.powersetCard

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
  {ι : Type*} [LinearOrder ι] {n : ℕ}

/-- If a basis vector annihilates a multivector by wedge, then it occurs in
every nonzero basis component. -/
lemma mem_of_wedge_eq_zero (b : Basis ι k M) (x : ⋀[k]^n M) (i : ι)
    (hx : wedge k n (b i) x = 0) (s : powersetCard ι n)
    (hs : (b.exteriorPower n).repr x s ≠ 0) :
    i ∈ s.val := by
  by_contra h
  let e := ofFinEmbEquiv.symm s
  have hne (j) : e j ≠ i := fun he ↦ h
    ((mem_range_ofFinEmbEquiv_symm_iff_mem s i).mp ⟨j, he⟩)
  let f : Fin (n + 1) → Dual k M := Fin.cons (b.coord i) (b.coord ∘ e)
  let g := pairingDual k M (n + 1) (ιMulti k (n + 1) f)
  suffices hh : ιMultiDual k n b s = g.comp (wedge k n (b i)) from
    hs <| by rw [basis_repr_apply, hh, LinearMap.comp_apply, hx, map_zero]
  apply linearMap_ext
  ext v
  change ιMultiDual k n b s (ιMulti k n v) =
    pairingDual k M (n + 1) (ιMulti k (n + 1) f) (wedge k n (b i) (ιMulti k n v))
  symm
  rw [wedge_ιMulti, pairingDual_ιMulti_ιMulti, ιMultiDual_apply_ιMulti, Matrix.det_succ_row_zero,
    Fin.sum_univ_succ, Finset.sum_eq_zero]
  · simp [f]
    congr 1
  · intro j _
    simp [f, Finsupp.single_eq_of_ne (hne j)]

private lemma annihilator_aux [Fintype ι] (b : Basis ι k M) (x : ⋀[k]^n M) (hx : x ≠ 0)
    (W : Submodule k M) (hW : ∀ v ∈ W, wedge k n v x = 0)
    (t : Finset ι) (ht : ∀ i ∈ t, b i ∈ W) :
    t.card ≤ n ∧ (t.card = n → x ∈ LinearMap.range (exteriorPower.map n W.subtype)) := by
  let c := b.exteriorPower n
  have hsub (s) (hs : c.repr x s ≠ 0) : t ⊆ s.val :=
    fun i hi ↦ mem_of_wedge_eq_zero b x i (hW _ (ht i hi)) s hs
  constructor
  · obtain ⟨s, hs⟩ : ∃ s, c.repr x s ≠ 0 := by
      by_contra! h
      exact hx (c.repr.injective <| by ext s; simp [h])
    exact (Finset.card_le_card (hsub s hs)).trans_eq s.prop
  intro he
  rw [← c.sum_repr x]
  refine Submodule.sum_mem _ (fun s _ ↦ ?_)
  by_cases hs : c.repr x s = 0
  · rw [hs, zero_smul]
    exact Submodule.zero_mem _
  apply Submodule.smul_mem
  have heq : t = s.val :=
    Finset.eq_of_subset_of_card_le (hsub s hs) (he.symm ▸ s.prop.le)
  let e := ofFinEmbEquiv.symm s
  have hw (i) : b (e i) ∈ W := by
    refine ht _ ?_
    rw [heq]
    exact (mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨i, rfl⟩
  refine ⟨ιMulti k n (fun i ↦ ⟨_, hw i⟩), ?_⟩
  rw [map_apply_ιMulti]
  exact (basis_apply k n b s).symm

/-- Any subspace annihilating a nonzero `n`-vector by wedge has dimension at most `n`.
Equality implies the multivector belongs to its top exterior power. -/
theorem finrank_mem_of_wedge_eq_zero [FiniteDimensional k M]
    (x : ⋀[k]^n M) (hx : x ≠ 0) (W : Submodule k M)
    (hW : ∀ v ∈ W, wedge k n v x = 0) :
    finrank k W ≤ n ∧ (finrank k W = n → x ∈ LinearMap.range (exteriorPower.map n W.subtype)) := by
  let v := W.subtype ∘ Module.finBasis k W
  have hv : LinearIndependent k v :=
    (Module.finBasis k W).linearIndependent.map' _ (Submodule.ker_subtype _)
  have h := hv.linearIndepOn_id
  let s := h.extend (subset_univ _)
  let b : Basis s k M := Basis.extend h
  let e : Fin (finrank k W) ↪ s := ⟨fun i ↦ ⟨v i, h.subset_extend _ ⟨i, rfl⟩⟩,
    fun _ _ he ↦ hv.injective (congrArg (Subtype.val : s → M) he)⟩
  classical
  let : LinearOrder s := linearOrderOfSTO WellOrderingRel
  let : Fintype s := Fintype.ofFinite _
  have ht : ∀ i ∈ Finset.univ.map e, b i ∈ W := by
    intro i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi
    rw [show b = Basis.extend h from rfl, Basis.extend_apply_self]
    exact (Module.finBasis k W j).prop
  simpa using annihilator_aux b x hx W hW _ ht

end OAI.NumberTheory.Langlands.exteriorPower

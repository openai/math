module

public import OAI.NumberTheory.Langlands.LatticeModifications.StepsBasic

/-!
# Scaling lattices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {R B : Type} [CommRing R] [CommRing B]
variable {V : Type} [AddCommGroup V] [Module R V]
variable {z : R} {π : R →+* B} {n r : ℕ} {L M : Submodule R V}

open scoped Pointwise

/-- Preimage of a lattice under multiplication by `z`. -/
def divide (z : R) (L : Submodule R V) : Submodule R V :=
  L.comap (LinearMap.lsmul R V z)

lemma mem_divide {x : V} : x ∈ divide z L ↔ z • x ∈ L := Iff.rfl

lemma le_divide : L ≤ divide z L := fun _ hx ↦ L.smul_mem _ hx

lemma divide_smul (hz : Function.Injective (fun x : V ↦ z • x)) (L : Submodule R V) :
    divide z (z • L) = L := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rintro ⟨y, hy, h⟩
  exact hz h ▸ hy

lemma smul_divide (hz : Function.Surjective (fun x : V ↦ z • x)) (L : Submodule R V) :
    z • divide z L = L := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · obtain ⟨y, rfl⟩ := hz x
    exact fun h ↦ ⟨y, h, rfl⟩

/-- The canonical scaling isomorphism. -/
def equivSmul (hz : Function.Injective (fun x : V ↦ z • x)) (L : Submodule R V) :
    L ≃ₗ[R] ↥(z • L) :=
  .ofBijective (((LinearMap.lsmul R V z).comp L.subtype).codRestrict (z • L)
      (fun x ↦ ⟨x, x.2, rfl⟩))
    ⟨fun _ _ e ↦ Subtype.ext (hz (congrArg Subtype.val e)), by
      rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩⟩

lemma equivSmul_apply (hz : Function.Injective (fun x : V ↦ z • x)) (x : L) :
    (equivSmul hz L x : V) = z • (x : V) := rfl

lemma IsLattice.smul (h : IsLattice z n L) : IsLattice z n (z • L) where
  invertible := h.invertible
  hasRank := h.hasRank.equiv (equivSmul h.invertible.1 L)
  spans x := by
    obtain ⟨k, hk⟩ := h.spans x
    exact ⟨k+1, by rw [pow_succ', mul_smul]; exact ⟨_, hk, rfl⟩⟩

lemma IsLattice.divide (h : IsLattice z n L) : IsLattice z n (divide z L) where
  invertible := h.invertible
  hasRank := by
    refine HasRank.equiv ?_ (equivSmul h.invertible.1 _).symm
    rw [smul_divide h.invertible.2]
    exact h.hasRank
  spans x := by obtain ⟨k, hk⟩ := h.spans x; exact ⟨k, le_divide hk⟩

lemma IsModification.smul_le (h : IsModification z π r L M) : z • L ≤ M := by
  rintro _ ⟨x, hx, rfl⟩
  exact h.smul_mem hx

lemma IsModification.le_divide (h : IsModification z π r L M) : L ≤ divide z M :=
  fun _ hx ↦ h.smul_mem hx

end OAI.NumberTheory.Langlands.LatticeModifications

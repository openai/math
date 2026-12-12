module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.BaseDefs
import OAI.NumberTheory.Transcendence.Groups.RSys.SubGroup
import OAI.NumberTheory.Transcendence.Groups.RSys.Graph
import OAI.NumberTheory.Transcendence.Groups.Group.Basic

/-!
# Étale stability

Under arithmetic comparison (indeed just the equality between the
algebraic monodromy group for one prime and the system group), a rational
subspace is a subobject as soon as it's stable at that prime.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open MumfordTate Matrix

variable {K : IntermediateField ℚ ℂ}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : Sys K n} {Y : Sys K m} {ℓ : Nat.Primes}

lemma Etale.coe_etGroup (h : X.Etale) (ℓ : Nat.Primes) :
    (X.etGroup ℓ : Set (GL n ℂ)) = zClosure (Set.range (X.rho ℓ)) :=
  coe_zSubgroupClosure (h.rhoHom ℓ).range

lemma Etale.etGroup_subset (h : X.Etale) {s : Set (GL n ℂ)} (hz : ZClosed s)
    (hs : ∀ σ, X.rho ℓ σ ∈ s) : (X.etGroup ℓ : Set (GL n ℂ)) ⊆ s := by
  rw [h.coe_etGroup]
  exact zClosure_minimal (Set.range_subset_iff.mpr hs) hz

lemma etGroup_le_iff {G : Subgroup (GL n ℂ)} (hz : ZClosed (G : Set (GL n ℂ))) :
    X.etGroup ℓ ≤ G ↔ ∀ σ, X.rho ℓ σ ∈ G :=
  (zSubgroupClosure_le_iff hz).trans Set.range_subset_iff

variable {U : Submodule ℂ (n → ℂ)}

lemma IsSub.stable_et (h : X.IsSub U) (ℓ σ) : MatStable (X.rho ℓ σ).val U :=
  h.stable _

lemma matStable_etGroup (h : ∀ σ, MatStable (X.rho ℓ σ).val U)
    {g} (hg : g ∈ X.etGroup ℓ) : MatStable g.val U :=
  mem_glSubStabilizer.mp
    ((etGroup_le_iff (zClosed_glSubStabilizer U)).mpr
      (fun σ => mem_glSubStabilizer.mpr (h σ)) hg)

lemma isSub_iff_et_of_le (h : X.group ≤ X.etGroup ℓ) :
    X.IsSub U ↔ DefinedOver ℚ (SetLike.coe U) ∧ ∀ σ, MatStable (X.rho ℓ σ).val U :=
  ⟨fun hu => ⟨hu.defined, hu.stable_et ℓ⟩, fun ⟨hr, hs⟩ =>
    isSub_iff_group.mpr ⟨hr, fun _ hg => matStable_etGroup hs (h hg)⟩⟩

lemma isHom_iff_et_of_le (h : (X.sum Y).group ≤ (X.sum Y).etGroup ℓ)
    {f : Matrix m n ℂ} :
    X.IsHom Y f ↔ IsRationalPoint ℚ f ∧
      ∀ σ, f * (X.rho ℓ σ).val = (Y.rho ℓ σ).val * f := by
  rw [← isSub_matGraph_iff, isSub_iff_et_of_le h, definedOver_matGraph_iff]
  simp_rw [sum_rho, matStable_matGraph_iff]

namespace ArithmeticComparison

lemma isSub_iff_et (h : X.ArithmeticComparison) (ℓ : Nat.Primes) :
    X.IsSub U ↔ DefinedOver ℚ (SetLike.coe U) ∧ ∀ σ, MatStable (X.rho ℓ σ).val U :=
  isSub_iff_et_of_le (h.etGroup_eq ℓ).ge

lemma isSub_of_et (h : X.ArithmeticComparison) (ℓ : Nat.Primes)
    {U : Submodule ℂ (n → ℂ)} (hU : DefinedOver ℚ (U : Set (n → ℂ)))
    (hs : ∀ σ ⦃v⦄, v ∈ U → (X.rho ℓ σ).val *ᵥ v ∈ U) : X.IsSub U :=
  (h.isSub_iff_et ℓ).mpr ⟨hU, hs⟩

lemma isHom_iff_et (h : (X.sum Y).ArithmeticComparison) (ℓ : Nat.Primes)
    {f : Matrix m n ℂ} :
    X.IsHom Y f ↔ IsRationalPoint ℚ f ∧
      ∀ σ, f * (X.rho ℓ σ).val = (Y.rho ℓ σ).val * f :=
  isHom_iff_et_of_le (h.etGroup_eq ℓ).ge

end ArithmeticComparison
end OAI.NumberTheory.Transcendence.Groups.RSys

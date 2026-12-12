module

public import OAI.NumberTheory.Transcendence.Geo.Wedge.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Determinant

/-!
# Bases for exterior powers

Transfer the Mathlib basis to `Wedge`. Also the volume isomorphism for
a finite free module with chosen basis.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Wedge

open Module Set

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {ι : Type*} {n a : ℕ}
def basis [LinearOrder ι] (n : ℕ) (b : Basis ι R M) :
    Basis (powersetCard ι n) R (Wedge R n M) :=
  b.exteriorPower n

lemma basis_apply [LinearOrder ι] (b : Basis ι R M) (s : powersetCard ι n) :
    basis n b s = wedge R n (b ∘ powersetCard.ofFinEmbEquiv.symm s) :=
  exteriorPower.basis_apply ..

lemma basis_top_apply (b : Basis (Fin n) R M) (s : powersetCard (Fin n) n) :
    basis n b s = wedge R n b := by
  have : Subsingleton (powersetCard (Fin n) n) :=
    (Nat.card_eq_one_iff_unique.mp (by rw [powersetCard.card]; simp)).1
  rw [Subsingleton.elim s (powersetCard.ofFinEmbEquiv ((OrderIso.refl _).toOrderEmbedding)), basis_apply,
    Equiv.symm_apply_apply]
  rfl

lemma ext_top (b : Basis (Fin n) R M) {S : Type*} [CommRing S] {N : Type*}
    [AddCommGroup N] [Module S N] {σ : R →+* S} {f g : Wedge R n M →ₛₗ[σ] N}
    (h : f (wedge R n b) = g (wedge R n b)) :
    f = g :=
  (basis n b).ext fun _ ↦ by rwa [basis_top_apply]
def volume (b : Basis (Fin n) R M) : Wedge R n M ≃ₗ[R] R :=
  LinearEquiv.ofLinearMap (lift b.det) (LinearMap.toSpanSingleton _ _ (wedge R n b))
    (LinearMap.ext_ring (by simp [Basis.det_self]))
    (ext_top b (by simp [Basis.det_self]))

@[simp] lemma volume_wedge (b : Basis (Fin n) R M) (v : Fin n → M) :
    volume b (wedge R n v) = b.det v :=
  lift_wedge ..

@[simp] lemma volume_symm_apply (b : Basis (Fin n) R M) (r : R) :
    (volume b).symm r = r • wedge R n b := rfl

lemma volume_smul (b : Basis (Fin n) R M) (x : Wedge R n M) :
    volume b x • wedge R n b = x :=
  (volume b).symm_apply_apply x

lemma subsingleton_of_basis_lt (b : Basis (Fin a) R M) (h : a < n) :
    Subsingleton (Wedge R n M) := by
  have : IsEmpty (powersetCard (Fin a) n) :=
    Finite.card_eq_zero_iff.mp (by rw [powersetCard.card, Nat.card_fin, Nat.choose_eq_zero_of_lt h])
  exact (basis n b).equivFun.injective.subsingleton
instance [Module.Free R M] : Module.Free R (Wedge R n M) :=
  exteriorPower.instFree _ _

instance [Module.Finite R M] : Module.Finite R (Wedge R n M) :=
  exteriorPower.instFinite

lemma finrank_eq [Nontrivial R] [Module.Free R M] [Module.Finite R M] :
    finrank R (Wedge R n M) = (finrank R M).choose n :=
  exteriorPower.finrank_eq R M n

end OAI.NumberTheory.Transcendence.Wedge

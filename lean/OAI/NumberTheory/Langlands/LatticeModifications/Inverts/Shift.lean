module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Algebra.Module.Equiv.Basic

/-! # Integral powers of a central element -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

abbrev Inverts (z : R) (V : Type) [AddCommGroup V] [Module R V] : Prop :=
  Function.Bijective (fun x : V => z • x)

namespace Inverts

open scoped Pointwise

variable {z : R} (h : Inverts z V)

def vec (h : Inverts z V) (i : ℤ) : V ≃ₗ[R] V :=
  LinearEquiv.ofBijective (z • (LinearMap.id : V →ₗ[R] V)) h ^ i

lemma vec_zero (x : V) : h.vec 0 x = x := by rw [vec, zpow_zero]; rfl

lemma vec_one (x : V) : h.vec 1 x = z • x := by rw [vec, zpow_one]; rfl

lemma vec_add (i j : ℤ) (x : V) : h.vec (i+j) x = h.vec i (h.vec j x) := by
  rw [vec, zpow_add, LinearEquiv.mul_apply]
  rfl

lemma vec_neg (i : ℤ) : h.vec (-i) = (h.vec i).symm := by
  rw [vec, zpow_neg]
  rfl

def shift (h : Inverts z V) (i : ℤ) (L : Submodule R V) : Submodule R V :=
  L.map (h.vec i).toLinearMap

lemma mem_shift {i : ℤ} {L : Submodule R V} {x : V} :
    x ∈ h.shift i L ↔ ∃ y ∈ L, h.vec i y = x := Iff.rfl

@[simp] lemma shift_zero (L : Submodule R V) : h.shift 0 L = L := by
  ext
  simp [mem_shift, vec_zero]

lemma shift_one (L : Submodule R V) : h.shift 1 L = z • L := by
  ext
  simp only [mem_shift, vec_one]
  rfl

lemma shift_add (i j : ℤ) (L : Submodule R V) :
    h.shift (i+j) L = h.shift i (h.shift j L) := by
  ext
  simp [mem_shift, vec_add]

@[simp] lemma shift_neg_shift (i : ℤ) (L : Submodule R V) :
    h.shift (-i) (h.shift i L) = L := by rw [← shift_add, neg_add_cancel, shift_zero]

@[simp] lemma shift_shift_neg (i : ℤ) (L : Submodule R V) :
    h.shift i (h.shift (-i) L) = L := by rw [← shift_add, add_neg_cancel, shift_zero]

lemma shift_injective (i : ℤ) : Function.Injective (h.shift i) :=
  Function.LeftInverse.injective (shift_neg_shift h i)

lemma shift_mono (i : ℤ) : Monotone (h.shift i) :=
  fun _ _ l => Submodule.map_mono l

lemma shift_le {L M : Submodule R V} (i : ℤ) :
    h.shift i L ≤ h.shift i M ↔ L ≤ M :=
  ⟨fun l => by simpa using h.shift_mono (-i) l, fun l => h.shift_mono i l⟩

def shiftEquiv (i : ℤ) (L : Submodule R V) : L ≃ₗ[R] (h.shift i L) :=
  Submodule.equivMapOfInjective (h.vec i).toLinearMap (h.vec i).injective L

lemma shiftEquiv_apply (i : ℤ) (L : Submodule R V) (x : L) :
    (h.shiftEquiv i L x : V) = h.vec i x := rfl

variable {R' V' : Type} [CommRing R'] [AddCommGroup V'] [Module R' V']
    {z' : R'} (h' : Inverts z' V') {σ : R →+* R'}

lemma map_vec (f : V →ₛₗ[σ] V') (e : σ z = z') (i : ℤ) (x : V) :
    f (h.vec i x) = h'.vec i (f x) := by
  subst z'
  induction i using Int.induction_on with
  | zero => rw [vec_zero, vec_zero]
  | succ i ih =>
    rw [add_comm, vec_add, vec_add, vec_one, vec_one, map_smulₛₗ, ih]
  | pred i ih =>
    apply (h'.vec 1).injective
    rw [← vec_add, vec_one, ← map_smulₛₗ, ← h.vec_one, ← vec_add,
      add_sub_cancel, ih]

end Inverts
end OAI.NumberTheory.Langlands.LatticeModifications

module

public import Mathlib.FieldTheory.Galois.Basic

/-!
# Field extensions given by explicit homomorphisms

When working with multiple embeddings between the same fields we often prefer
an explicit map `f : K →+* L` to a typeclass. This file provides:
* `f.degree` (finite rank, junk 0 in infinite dimension);
* `f.IsGalois` (no finiteness requirement; for that use `f.Finite`);
* `f.Gal` (automorphism group, for any `f`, without topology assumed).

All three unwrap to the usual notions for the algebra instance `f.toAlgebra`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RingHom
open _root_.RingHom
open Langlands

variable {K L : Type*} [Field K] [Field L] (f : K →+* L)

/-- Degree of a field extension; 0 if infinite. -/
def degree : ℕ :=
  letI := f.toAlgebra
  Module.finrank K L

/-- Galois extension of fields. -/
def IsGalois : Prop :=
  letI := f.toAlgebra
  _root_.IsGalois K L

/-- Automorphisms of field `L` fixing `K` via `f`. -/
def Gal :=
  letI := f.toAlgebra
  L ≃ₐ[K] L

namespace Gal

instance : Group f.Gal :=
  inferInstanceAs (letI := f.toAlgebra; Group (L ≃ₐ[K] L))

instance : EquivLike f.Gal L L :=
  inferInstanceAs (letI := f.toAlgebra; EquivLike (L ≃ₐ[K] L) L L)

instance : RingEquivClass f.Gal L L :=
  inferInstanceAs (letI := f.toAlgebra; RingEquivClass (L ≃ₐ[K] L) L L)

variable {f}

@[ext] theorem ext {g h : f.Gal} (he : ∀ x, g x = h x) : g = h := DFunLike.ext _ _ he

/-- Underlying ring automorphism. -/
def toRingEquiv (g : f.Gal) : L ≃+* L :=
  letI := f.toAlgebra
  AlgEquiv.toRingEquiv (R := K) g

@[simp] theorem toRingEquiv_apply (g : f.Gal) (x : L) : g.toRingEquiv x = g x := rfl

/-- Underlying ring homomorphism. -/
def toRingHom (g : f.Gal) : L →+* L := g

@[simp] theorem toRingHom_apply (g : f.Gal) (x : L) : g.toRingHom x = g x := rfl

@[simp] theorem fix (g : f.Gal) (x : K) : g (f x) = f x :=
  letI := f.toAlgebra
  AlgEquiv.commutes (R := K) g x

/-- Constructor from a ring automorphism. -/
def mk (f : K →+* L) (g : L ≃+* L) (hg : ∀ x, g (f x) = f x) : f.Gal :=
  letI := f.toAlgebra
  show L ≃ₐ[K] L from { g with commutes' := hg }

@[simp] theorem mk_apply (g : L ≃+* L) (hg) (x : L) : mk f g hg x = g x := rfl

@[simp] theorem one_apply (x : L) : (1 : f.Gal) x = x := rfl

@[simp] theorem mul_apply (g h : f.Gal) (x : L) : (g * h) x = g (h x) := rfl

@[simp] theorem inv_apply_apply (g : f.Gal) (x : L) : g⁻¹ (g x) = x := by
  rw [← mul_apply, inv_mul_cancel, one_apply]

@[simp] theorem apply_inv_apply (g : f.Gal) (x : L) : g (g⁻¹ x) = x := by
  rw [← mul_apply, mul_inv_cancel, one_apply]

end Gal

theorem Finite.gal {f : K →+* L} (h : f.Finite) : _root_.Finite f.Gal := by
  let := f.toAlgebra
  have : FiniteDimensional K L := h
  change _root_.Finite (L ≃ₐ[K] L)
  infer_instance

theorem IsGalois.card_gal {f : K →+* L} (h : f.IsGalois) (hf : f.Finite) :
    Nat.card f.Gal = f.degree := by
  let := f.toAlgebra
  have : FiniteDimensional K L := hf
  have : _root_.IsGalois K L := h
  exact _root_.IsGalois.card_aut_eq_finrank K L

variable (K L) [alg : Algebra K L]

@[simp] theorem degree_algebraMap : (algebraMap K L).degree = Module.finrank K L := by
  unfold degree
  rw [show (algebraMap K L).toAlgebra = alg by exact Algebra.algebra_ext _ _ fun _ => rfl]

@[simp] theorem isGalois_algebraMap : (algebraMap K L).IsGalois ↔ _root_.IsGalois K L := by
  unfold IsGalois
  rw [show (algebraMap K L).toAlgebra = alg by exact Algebra.algebra_ext _ _ fun _ => rfl]

/-- For the algebra map, `RingHom.Gal` is equivalent to the usual Galois group. -/
def galEquiv : (algebraMap K L).Gal ≃* (L ≃ₐ[K] L) where
  toFun g := { g.toRingEquiv with commutes' := g.fix }
  invFun g := Gal.mk _ g.toRingEquiv g.commutes
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable {K L}

@[simp] theorem galEquiv_apply (g : (algebraMap K L).Gal) (x : L) :
    galEquiv K L g x = g x := rfl

@[simp] theorem galEquiv_symm_apply (g : L ≃ₐ[K] L) (x : L) :
    (galEquiv K L).symm g x = g x := rfl

end OAI.NumberTheory.Langlands.RingHom

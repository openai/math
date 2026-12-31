module

public import OAI.NumberTheory.Langlands.FRep.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Characteristic polynomials of representations

Basic identities. Operations on representations in `RootsBasic`.
-/

public section

namespace OAI.NumberTheory.Langlands.Polynomial
open _root_.Polynomial

variable {R : Type*} [CommRing R]

lemma reverse_one : (1 : R[X]).reverse = 1 := by simpa using reverse_C (1 : R)

lemma reverse_X : (X : R[X]).reverse = 1 := by simpa [reverse_one] using reverse_mul_X (1 : R[X])

lemma reverse_X_sub_C [Nontrivial R] (a : R) : (X - C a).reverse = 1 - C a * X := by
  rw [sub_eq_add_neg, ← map_neg, reverse_add_C, reverse_X]
  simp [sub_eq_add_neg]

lemma reverse_prod_X_sub_C [IsDomain R] (s : Multiset R) :
    (s.map (X - C ·)).prod.reverse = (s.map (1 - C · * X)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [reverse_one]
  | cons a s ih => simp [reverse_mul_of_domain, reverse_X_sub_C, ih]

end OAI.NumberTheory.Langlands.Polynomial

open Polynomial OAI.NumberTheory.Langlands.Polynomial

namespace OAI.NumberTheory.Langlands.FRep

variable {k : Type} [Field k] {G : Type*} [Group G] (X : FRep k G) (g : G)

theorem charpoly_monic : (X.charpoly g).Monic := LinearMap.charpoly_monic _

@[simp] theorem natDegree_charpoly : (X.charpoly g).natDegree = X.dim :=
  LinearMap.charpoly_natDegree _

theorem det_eq_sign_coeff_charpoly : X.det g = (-1) ^ X.dim * (X.charpoly g).coeff 0 :=
  LinearMap.det_eq_sign_charpoly_coeff (X.ρ g)

theorem coeff_charpoly_zero_ne_zero : (X.charpoly g).coeff 0 ≠ 0 := by
  intro h
  apply ((Group.isUnit g).map X.det).ne_zero
  rw [det_eq_sign_coeff_charpoly, h, mul_zero]

@[simp] theorem natDegree_euler : (X.euler g).natDegree = X.dim := by
  rw [euler, reverse_natDegree, natDegree_charpoly,
    natTrailingDegree_eq_zero.mpr (.inr (X.coeff_charpoly_zero_ne_zero g)), Nat.sub_zero]

@[simp] theorem reverse_euler : (X.euler g).reverse = X.charpoly g := by
  ext n
  rw [coeff_reverse, natDegree_euler, euler, coeff_reverse, natDegree_charpoly]
  simp

theorem euler_eq_iff (Y : FRep k G) (h : G) :
    X.euler g = Y.euler h ↔ X.charpoly g = Y.charpoly h :=
  ⟨fun he => by rw [← reverse_euler, he, reverse_euler], congrArg reverse⟩

@[simp] theorem coeff_euler_zero : (X.euler g).coeff 0 = 1 :=
  (coeff_zero_reverse _).trans (X.charpoly_monic g)

theorem coeff_euler_one : (X.euler g).coeff 1 = -X.char g := by
  rw [euler, coeff_one_reverse, char, LinearMap.trace_eq_matrix_trace k (Module.finBasis k X),
    Matrix.trace_eq_neg_charpoly_nextCoeff, neg_neg, LinearMap.charpoly_toMatrix]
  rfl

@[simp] theorem zero_notMem_roots : 0 ∉ X.roots g := by
  rw [roots, mem_roots (X.charpoly_monic g).ne_zero, IsRoot, ← coeff_zero_eq_eval_zero]
  exact X.coeff_charpoly_zero_ne_zero g

namespace Iso

variable {X Y : FRep k G}

theorem charpoly (h : X.Iso Y) : X.charpoly = Y.charpoly := by
  obtain ⟨e⟩ := h
  funext g
  rw [FRep.charpoly, FRep.charpoly, ← e.conj_apply_self, LinearEquiv.charpoly_conj]

theorem euler (h : X.Iso Y) : X.euler = Y.euler := by
  unfold FRep.euler
  rw [h.charpoly]

theorem roots (h : X.Iso Y) : X.roots = Y.roots := by
  unfold FRep.roots
  rw [h.charpoly]

end Iso

theorem charpoly_eq_of_splits (hs : (X.charpoly g).Splits) :
    X.charpoly g = ((X.roots g).map (Polynomial.X - C ·)).prod :=
  hs.eq_prod_roots_of_monic (X.charpoly_monic g)

theorem euler_eq_of_splits (hs : (X.charpoly g).Splits) :
    X.euler g = ((X.roots g).map (1 - C · * Polynomial.X)).prod :=
  by rw [euler, X.charpoly_eq_of_splits g hs, reverse_prod_X_sub_C]

theorem card_roots_of_splits (hs : (X.charpoly g).Splits) :
    (X.roots g).card = X.dim :=
  hs.natDegree_eq_card_roots.symm.trans (X.natDegree_charpoly g)

theorem sum_roots_of_splits (hs : (X.charpoly g).Splits) :
    (X.roots g).sum = X.char g :=
  (Module.End.trace_eq_sum_roots_charpoly_of_splits hs).symm

theorem prod_roots_of_splits (hs : (X.charpoly g).Splits) :
    (X.roots g).prod = X.det g :=
  (Module.End.det_eq_prod_roots_charpoly_of_splits hs).symm

variable [IsAlgClosed k]

theorem splits_charpoly : (X.charpoly g).Splits := IsAlgClosed.splits _

theorem charpoly_eq : X.charpoly g = ((X.roots g).map (Polynomial.X - C ·)).prod :=
  X.charpoly_eq_of_splits g (X.splits_charpoly g)

theorem euler_eq : X.euler g = ((X.roots g).map (1 - C · * Polynomial.X)).prod :=
  X.euler_eq_of_splits g (X.splits_charpoly g)

@[simp] theorem card_roots : (X.roots g).card = X.dim :=
  X.card_roots_of_splits g (X.splits_charpoly g)

@[simp] theorem sum_roots : (X.roots g).sum = X.char g :=
  X.sum_roots_of_splits g (X.splits_charpoly g)

@[simp] theorem prod_roots : (X.roots g).prod = X.det g :=
  X.prod_roots_of_splits g (X.splits_charpoly g)

theorem charpoly_eq_iff (Y : FRep k G) (h : G) :
    X.charpoly g = Y.charpoly h ↔ X.roots g = Y.roots h :=
  ⟨congrArg Polynomial.roots, fun he => by rw [X.charpoly_eq, Y.charpoly_eq, he]⟩

end OAI.NumberTheory.Langlands.FRep

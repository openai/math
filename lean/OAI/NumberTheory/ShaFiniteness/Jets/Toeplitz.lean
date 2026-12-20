module

public import OAI.NumberTheory.ShaFiniteness.Jets.Jet
public import Mathlib.Data.Matrix.Composition
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # Matrices acting on jets

`toe` is the regular representation, in **reverse** order of
coefficients.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.Jet

open Matrix Module

variable {R S ι κ ν : Type*} [CommRing R] [CommRing S] {n : ℕ}

@[no_expose] def basis : Basis (Fin n) R (Jet n R) :=
  Basis.ofEquivFun coordinates

@[simp] lemma basis_apply (i : Fin n) : basis (R := R) i = ind ^ i.val := by
  ext j; simp [basis, Pi.single_apply, Fin.val_inj]

@[simp] lemma basis_repr (p : Jet n R) (i : Fin n) :
    basis.repr p i = cf i p := by rfl


@[no_expose] def regular : Jet n R →ₐ[R] Matrix (Fin n) (Fin n) R :=
  (LinearMap.toMatrixAlgEquiv basis).toAlgHom.comp (Algebra.lmul _ _)

lemma regular_apply (p : Jet n R) (i j) :
    regular p i j = cf i (p * ind ^ j.val) := by
  change LinearMap.toMatrix basis basis ((Algebra.lmul R _) p) i j = _
  rw [LinearMap.toMatrix_apply, basis_apply]; rfl

@[no_expose] def scan : End R (Jet n R) ≃ₐ[R] Matrix (Fin n) (Fin n) R :=
  (LinearMap.toMatrixAlgEquiv basis).trans (Matrix.reindexAlgEquiv _ _ Fin.revPerm)

lemma scan_apply (L : End R (Jet n R)) (i j) :
    scan L i j = cf i.rev (L (ind ^ j.rev.val)) := by
  change LinearMap.toMatrix basis basis L i.rev j.rev = _
  rw [LinearMap.toMatrix_apply, basis_apply]; rfl

@[no_expose] def toe : Jet n R →ₐ[R] Matrix (Fin n) (Fin n) R :=
  scan.toAlgHom.comp (Algebra.lmul _ _)

lemma toe_apply (p : Jet n R) (i j) :
    toe p i j = cf i.rev (p * ind ^ j.rev.val) :=
  scan_apply ((Algebra.lmul R _) p) _ _

lemma toe_coeff (p : Jet n R) (i j) :
    toe p i j = if i ≤ j then cf (diff j i) p else 0 := by
  rw [toe_apply, cf_mul_ind_pow]
  have he : diff i.rev j.rev = diff j i := Fin.ext (by simp; omega)
  simp only [he, ← Fin.le_def, Fin.rev_le_rev]

@[simp] lemma toe_con_apply (c : R) (i j) :
    toe (con n c) i j = if i = j then c else 0 := by
  simp only [toe_apply, cf_con_mul, cf_ind_pow, Fin.val_inj]; simp

lemma toe_extend (f : R →+* S) (p : Jet n R) (i j) :
    toe (extend f p) i j = f (toe p i j) := by simp [toe_coeff, apply_ite f]

lemma scan_toe (s : Jet n R →ₐ[R] Jet n R) (p) :
    scan s.toLinearMap * toe p = toe (s p) * scan s.toLinearMap := by
  change scan _ * scan ((Algebra.lmul R _) _) = scan ((Algebra.lmul R _) _) * scan _
  rw [← _root_.map_mul, ← _root_.map_mul]
  congr 1
  exact LinearMap.ext (fun q => show s (p*q) = _ from _root_.map_mul s p q)

lemma scan_upper (s : Jet n R →ₐ[R] Jet n R) (h : ind ∣ s ind)
    {i j : Fin n} (hj : j < i) : scan s.toLinearMap i j = 0 := by
  obtain ⟨q,h⟩ := h
  rw [scan_apply, AlgHom.toLinearMap_apply, map_pow, h, mul_pow, mul_comm,
    cf_mul_ind_pow, ite_eq_right]
  exact not_le_of_gt (Fin.rev_lt_rev.mpr hj)

lemma scan_unit (s : Jet n R ≃ₐ[R] Jet n R) :
    IsUnit (scan s.toAlgHom.toLinearMap) :=
  (show IsUnit (s.toAlgHom.toLinearMap : End R (Jet n R)) from
    ⟨⟨_, s.symm.toAlgHom.toLinearMap, LinearMap.ext (s.apply_symm_apply),
        LinearMap.ext (s.symm_apply_apply)⟩, rfl⟩).map scan

@[no_expose] def flatten (M : Matrix ι κ (Jet n R)) : Matrix (ι × Fin n) (κ × Fin n) R :=
  Matrix.comp _ _ _ _ _ (M.map toe)

lemma flatten_apply (M : Matrix ι κ (Jet n R)) (i j) :
    flatten M i j = toe (M i.1 j.1) i.2 j.2 := by rfl

lemma flatten_mul [Fintype κ] (M : Matrix ι κ (Jet n R)) (N : Matrix κ ν (Jet n R)) :
    flatten (M * N) = flatten M * flatten N := by
  ext
  simp [flatten_apply, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

variable [Fintype ι] [DecidableEq ι]

@[no_expose] def flat : Matrix ι ι (Jet n R) →+* Matrix (ι × Fin n) (ι × Fin n) R :=
  (Matrix.compRingEquiv ..).toRingHom.comp toe.toRingHom.mapMatrix

lemma flat_apply (M : Matrix ι ι (Jet n R)) (i j) :
    flat M i j = toe (M i.1 j.1) i.2 j.2 := by rfl

lemma flat_eq (M : Matrix ι ι (Jet n R)) : flat M = flatten M := by rfl

lemma flat_coeff (M : Matrix ι ι (Jet n R)) (i j) :
    flat M i j = if i.2 ≤ j.2 then cf (diff j.2 i.2) (M i.1 j.1) else 0 :=
  by rw [flat_apply, toe_coeff]

lemma flat_extend (f : R →+* S) (M : Matrix ι ι (Jet n R)) :
    flat (M.map (extend f)) = (flat M).map f := by
  ext; simp [flat_apply, toe_extend]

end OAI.NumberTheory.ShaFiniteness.Jets.Jet

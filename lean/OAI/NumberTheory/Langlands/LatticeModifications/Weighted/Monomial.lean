module

public import Mathlib.Data.Matrix.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Weighted
public import OAI.NumberTheory.Langlands.Witt.Laurent

/-! # Monomial matrices with powers of a scalar -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Weighted

variable {I : Type} (M : Weighted I)

instance : Inv (Weighted I) := ⟨fun M => ⟨M.perm.symm, fun i => -M.weight (M.perm.symm i)⟩⟩

@[simp] lemma inv_perm : M⁻¹.perm = M.perm.symm := rfl
@[simp] lemma inv_weight (i : I) : M⁻¹.weight i = -M.weight (M.perm.symm i) := rfl

variable {R : Type} [CommRing R] [DecidableEq I] (u : Rˣ)

/-- Monomial matrix whose entries on the arrows are powers of `u`. -/
def monomial : Matrix I I R :=
  Matrix.of fun i j => if M.perm i = j then ↑(u ^ M.weight i) else 0

lemma monomial_apply (i j : I) :
    M.monomial u i j = if M.perm i = j then ↑(u ^ M.weight i) else 0 := rfl

@[simp] lemma one_monomial : (1 : Weighted I).monomial u = 1 := by
  ext i j
  simp [monomial_apply, Matrix.one_apply]

variable [Fintype I]

lemma monomial_mul_apply {J : Type} (x : Matrix I J R) (i : I) (j : J) :
    (M.monomial u * x) i j = ↑(u ^ M.weight i) * x (M.perm i) j := by
  simp [Matrix.mul_apply, monomial_apply]

lemma mul_monomial_apply_perm {J : Type} (x : Matrix J I R) (i : J) (j : I) :
    (x * M.monomial u) i (M.perm j) = x i j * ↑(u ^ M.weight j) := by
  simp [Matrix.mul_apply, monomial_apply]

/-- The invertible monomial matrix. -/
def monomialUnit : (Matrix I I R)ˣ where
  val := M.monomial u
  inv := (M⁻¹).monomial u
  val_inv := by ext i j; simp [monomial_mul_apply, monomial_apply, Matrix.one_apply]
  inv_val := by ext i j; simp [monomial_mul_apply, monomial_apply, Matrix.one_apply]

@[simp] lemma coe_monomialUnit : (M.monomialUnit u).val = M.monomial u := rfl

@[simp] lemma coe_monomialUnit_inv : ((M.monomialUnit u)⁻¹).val = (M⁻¹).monomial u := rfl

variable {S : Type} [CommRing S]

lemma map_monomial (f : R →+* S) :
    f.mapMatrix (M.monomial u) =
      M.monomial (Units.map f.toMonoidHom u) := by
  ext i j
  simp [monomial_apply, ← map_zpow]
  split <;> simp

open _root_.OAI.NumberTheory.Langlands.Witt

variable (p : ℕ) [Fact p.Prime]

/-- The monomial matrix over the rational Witt ring; entries on the arrows are
powers of `p`. -/
abbrev matrix (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] :
    Matrix I I (Laurent p R) :=
  M.monomial (Laurent.pu p R)

lemma map_matrix (f : Laurent p R →+* Laurent p S) :
    f.mapMatrix (M.matrix p R) = M.matrix p S := by
  have h : Units.map f.toMonoidHom (Laurent.pu p R) = Laurent.pu p S :=
    Units.ext (map_natCast f p)
  rw [matrix, map_monomial, h]

end OAI.NumberTheory.Langlands.LatticeModifications.Weighted

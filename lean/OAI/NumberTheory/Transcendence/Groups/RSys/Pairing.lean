module

public import OAI.NumberTheory.Transcendence.Groups.RSys.TateDefs
import OAI.NumberTheory.Transcendence.Groups.RSys.Tate
import OAI.NumberTheory.Transcendence.Groups.RSys.Hom

/-!
# Pairings of systems

A pairing to a line as a row matrix (in particular to write polarizations
as bilinear morphisms).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Matrix

namespace Groups.RSys

open scoped Kronecker

variable {n m : Type}

/-- Bilinear pairing as row matrix. -/
def pairingRow (B : Matrix n m ℂ) : Matrix Unit (n × m) ℂ := of fun _ p => B p.1 p.2

lemma pairingRow_eq {B B' : Matrix n m ℂ} :
    pairingRow B = pairingRow B' ↔ B = B' :=
  ⟨fun h => ext fun i j => congrArg (fun M => M () (i,j)) h, congrArg pairingRow⟩

lemma pairingRow_rat {B : Matrix n m ℂ} :
    IsRationalPoint ℚ (pairingRow B) ↔ IsRationalPoint ℚ B := by
  rw [isRationalPoint_matrix_iff, isRationalPoint_matrix_iff]
  exact ⟨fun h i j => h () (i,j), fun h _ p => h p.1 p.2⟩

lemma mul_pairingRow (c : Matrix Unit Unit ℂ) (B : Matrix n m ℂ) :
    c * pairingRow B = pairingRow (c () () • B) := by
  ext; simp [mul_apply, pairingRow]

variable [Fintype n] [Fintype m]

lemma pairingRow_apply (B : Matrix n m ℂ) (x : n → ℂ) (y : m → ℂ) :
    (pairingRow B *ᵥ vecTensor x y) () = x ⬝ᵥ (B *ᵥ y) := by
  simp [pairingRow, mulVec, dotProduct, Fintype.sum_prod_type,
    vecTensor_apply, Finset.mul_sum, mul_left_comm]

lemma pairingRow_mul (B : Matrix n m ℂ) (x : Matrix n n ℂ) (y : Matrix m m ℂ) :
    pairingRow B * (x ⊗ₖ y) = pairingRow (xᵀ * (B * y)) := by
  ext
  simp [pairingRow, mul_apply, Fintype.sum_prod_type, Finset.mul_sum, mul_left_comm]

variable {K : IntermediateField ℚ ℂ} {I : Type*} [DecidableEq n] [DecidableEq m]

lemma pairingRow_isHom (X : RSys K I n) (Y : RSys K I m) (T : RSys K I Unit)
    (B : Matrix n m ℂ) :
    (X.tens Y).IsHom T (pairingRow B) ↔ Y.IsHom (X.dual.lineTwist T) B := by
  rw [isHom_iff_gen, isHom_iff_gen, pairingRow_rat]
  refine and_congr Iff.rfl (forall_congr' fun i => ?_)
  rw [tens_gen, lineTwist_gen, dual_gen, glTens_val, gl_smul_val, glDual_val, gl1_val,
    pairingRow_mul, mul_pairingRow, pairingRow_eq, Matrix.smul_mul, ← Matrix.mul_smul]
  dsimp only
  constructor <;> intro h
  · rw [← h, ← Matrix.mul_assoc, ← transpose_mul, Units.mul_inv, transpose_one, Matrix.one_mul]
  · rw [h, ← Matrix.mul_assoc, ← transpose_mul, Units.inv_mul, transpose_one, Matrix.one_mul]

lemma dR_pairingRow (X : RSys K I n) (Y : RSys K I m) (T : RSys K I Unit)
    (B : Matrix n m ℂ) :
    (X.tens Y).dR T (pairingRow B) =
      pairingRow (Y.dR (X.dual.lineTwist T) B) := by
  rw [dR_eq_iff, tens_P, glTens_val, pairingRow_mul, mul_pairingRow, pairingRow_eq]
  rw [dR_comm, lineTwist_P, dual_P, gl_smul_val, glDual_val, gl1_val]
  dsimp only
  rw [Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_assoc, ← transpose_mul,
    Units.inv_mul, transpose_one, Matrix.one_mul]

end Groups.RSys

end OAI.NumberTheory.Transcendence

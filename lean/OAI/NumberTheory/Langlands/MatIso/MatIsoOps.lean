module

public import OAI.NumberTheory.Langlands.MatIso
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Kronecker products and block moves
-/

@[expose] public section

noncomputable section

open scoped Kronecker

namespace OAI.NumberTheory.Langlands.MatIso

variable {I J K L M N : Type*} [Finite I] [Finite J] [Finite K] [Finite L] [Finite M] [Finite N]

/-! ### Tensor products -/

/-- Kronecker product, target indices first. -/
def kronecker (f : MatIso I J) (g : MatIso K L) : MatIso (I × K) (J × L) := by
  classical
  letI := Fintype.ofFinite I
  letI := Fintype.ofFinite J
  letI := Fintype.ofFinite K
  letI := Fintype.ofFinite L
  apply ofInverse (f.mat ⊗ₖ g.mat) (f.invMat ⊗ₖ g.invMat)
  · rw [← Matrix.mul_kronecker_mul, mat_inverse, mat_inverse, Matrix.one_kronecker_one]
  · rw [← Matrix.mul_kronecker_mul, inverse_mat, inverse_mat, Matrix.one_kronecker_one]

theorem mat_kronecker (f : MatIso I J) (g : MatIso K L) :
    (f.kronecker g).mat = f.mat ⊗ₖ g.mat := rfl

@[simp] theorem mat_kronecker_apply (f : MatIso I J) (g : MatIso K L) (j : J × L) (i : I × K) :
    (f.kronecker g).mat j i = f.mat j.1 i.1 * g.mat j.2 i.2 := rfl

@[simp] theorem symm_kronecker (f : MatIso I J) (g : MatIso K L) :
    (f.kronecker g).symm = f.symm.kronecker g.symm := rfl

@[simp] theorem refl_kronecker_refl : (refl I).kronecker (refl K) = refl _ := by
  classical
  apply ext
  rw [mat_kronecker, mat_refl, mat_refl, mat_refl, Matrix.one_kronecker_one]

theorem trans_kronecker_trans (f : MatIso I J) (f' : MatIso J K) (g : MatIso L M)
    (g' : MatIso M N) :
    (f.trans f').kronecker (g.trans g') = (f.kronecker g).trans (f'.kronecker g') := by
  let := Fintype.ofFinite J
  let := Fintype.ofFinite M
  apply ext
  simp only [mat_kronecker, mat_trans, Matrix.mul_kronecker_mul]

theorem mul_kronecker_mul (f f' : MatIso I I) (g g' : MatIso J J) :
    (f * f').kronecker (g * g') = f.kronecker g * f'.kronecker g' :=
  trans_kronecker_trans ..

/-! ### Blocks -/

variable {A B : I → Type*} [∀ i, Finite (A i)] [∀ i, Finite (B i)]

/-- Independent change of basis on each of a family of blocks. -/
def blocks (f : ∀ i, MatIso (A i) (B i)) : MatIso (Σ i, A i) (Σ i, B i) := by
  classical
  letI := Fintype.ofFinite I
  letI := fun i => Fintype.ofFinite (A i)
  letI := fun i => Fintype.ofFinite (B i)
  apply ofInverse (Matrix.blockDiagonal' fun i => (f i).mat)
    (Matrix.blockDiagonal' fun i => (f i).invMat)
  · simp only [← Matrix.blockDiagonal'_mul, mat_inverse]
    exact Matrix.blockDiagonal'_one
  · simp only [← Matrix.blockDiagonal'_mul, inverse_mat]
    exact Matrix.blockDiagonal'_one

theorem mat_blocks [d : DecidableEq I] (f : ∀ i, MatIso (A i) (B i)) :
    (blocks f).mat = Matrix.blockDiagonal' fun i => (f i).mat := by
  rw [Subsingleton.elim d (Classical.typeDecidableEq I)]
  rfl

@[simp] theorem symm_blocks (f : ∀ i, MatIso (A i) (B i)) :
    (blocks f).symm = blocks fun i => (f i).symm := rfl

@[simp] theorem mat_blocks_eq (f : ∀ i, MatIso (A i) (B i)) {i} (b : B i) (a : A i) :
    (blocks f).mat ⟨i,b⟩ ⟨i,a⟩ = (f i).mat b a := by
  classical
  rw [mat_blocks, Matrix.blockDiagonal'_apply_eq]

theorem mat_blocks_ne (f : ∀ i, MatIso (A i) (B i)) {i j} (h : i ≠ j) (b : B i) (a : A j) :
    (blocks f).mat ⟨i,b⟩ ⟨j,a⟩ = 0 := by
  classical
  rw [mat_blocks, Matrix.blockDiagonal'_apply_ne _ _ _ h]

def blocksProd (f : I → MatIso J K) : MatIso (I × J) (I × K) :=
  (blocks f).pull (Equiv.sigmaEquivProd I J).symm (Equiv.sigmaEquivProd I K).symm

@[simp] theorem symm_blocksProd (f : I → MatIso J K) :
    (blocksProd f).symm = blocksProd fun i => (f i).symm := rfl

theorem mat_blocksProd_apply [DecidableEq I] (f : I → MatIso J K) (k : I × K) (j : I × J) :
    (blocksProd f).mat k j = if k.1 = j.1 then (f k.1).mat k.2 j.2 else 0 := by
  obtain ⟨i,k⟩ := k
  obtain ⟨i',j⟩ := j
  change (blocks f).mat ⟨i,k⟩ ⟨i',j⟩ = if i = i' then _ else _
  split_ifs with h
  · subst i'
    exact mat_blocks_eq ..
  · exact mat_blocks_ne _ h ..

theorem blocksProd_const (g : MatIso J K) :
    (blocksProd fun _ : I => g) = (refl I).kronecker g := by
  classical
  ext i j
  rw [mat_blocksProd_apply, mat_kronecker_apply, mat_refl, Matrix.one_apply, ite_mul, one_mul,
    zero_mul]

/-! ### Integral moves -/

theorem Integral.trans {f : MatIso I J} {g : MatIso J K} (hf : f.Integral)
    (hg : g.Integral) : (f.trans g).Integral := by
  let := Fintype.ofFinite J
  choose a ha using hf
  choose b hb using hg
  intro k i
  exact ⟨∑ j, b k j * a j i, by simp [mat_trans, Matrix.mul_apply, ha, hb]⟩

theorem Integral.pull {f : MatIso I J} (hf : f.Integral) (e : K ≃ I) (d : L ≃ J) :
    (f.pull e d).Integral := fun _ _ => hf _ _

theorem integral_refl : (refl I).Integral := by
  classical
  intro j i
  rw [mat_refl, Matrix.one_apply]
  split_ifs <;> [exact ⟨1, Int.cast_one⟩; exact ⟨0, Int.cast_zero⟩]

theorem Integral.kronecker {f : MatIso I J} {g : MatIso K L} (hf : f.Integral)
    (hg : g.Integral) : (f.kronecker g).Integral := by
  intro j i
  obtain ⟨a,ha⟩ := hf j.1 i.1
  obtain ⟨b,hb⟩ := hg j.2 i.2
  exact ⟨a*b, by rw [Int.cast_mul, mat_kronecker_apply, ha, hb]⟩

theorem integral_blocks {f : ∀ i, MatIso (A i) (B i)} (hf : ∀ i, (f i).Integral) :
    (blocks f).Integral := by
  rintro ⟨i,b⟩ ⟨j,a⟩
  by_cases h : i = j
  · subst j
    rw [mat_blocks_eq]
    exact hf i _ _
  · rw [mat_blocks_ne _ h]
    exact ⟨0, Int.cast_zero⟩

theorem Unimod.trans {f : MatIso I J} {g : MatIso J K} (hf : f.Unimod) (hg : g.Unimod) :
    (f.trans g).Unimod := ⟨hf.1.trans hg.1, hg.2.trans hf.2⟩

theorem Unimod.symm {f : MatIso I J} (hf : f.Unimod) : f.symm.Unimod := ⟨hf.2,hf.1⟩

theorem Unimod.pull {f : MatIso I J} (hf : f.Unimod) (e : K ≃ I) (d : L ≃ J) :
    (f.pull e d).Unimod := ⟨hf.1.pull e d, hf.2.pull d e⟩

theorem unimod_refl : (refl I).Unimod := ⟨integral_refl,integral_refl⟩

theorem unimod_ofEquiv (e : I ≃ J) : (ofEquiv e).Unimod := unimod_refl.pull ..

theorem Unimod.mul {f g : MatIso I I} (hf : f.Unimod) (hg : g.Unimod) : (f * g).Unimod :=
  hg.trans hf

theorem Unimod.kronecker {f : MatIso I J} {g : MatIso K L} (hf : f.Unimod) (hg : g.Unimod) :
    (f.kronecker g).Unimod := ⟨hf.1.kronecker hg.1, hf.2.kronecker hg.2⟩

theorem unimod_blocks {f : ∀ i, MatIso (A i) (B i)} (hf : ∀ i, (f i).Unimod) :
    (blocks f).Unimod :=
  ⟨integral_blocks fun i => (hf i).1, integral_blocks fun i => (hf i).2⟩

theorem unimod_blocksProd {f : I → MatIso J K} (hf : ∀ i, (f i).Unimod) :
    (blocksProd f).Unimod := (unimod_blocks hf).pull ..

end OAI.NumberTheory.Langlands.MatIso

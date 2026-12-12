module

public import OAI.NumberTheory.Transcendence.Schanuel.Register.Digits

/-!
# Coordinates and real transformations on a tuple of complex digits

`ComplexDigits` combinators for organizing complex slots into groups.
`Chip.round` (real) and `ComplexDigits.round` (complex): apply a matrix in
unsigned representatives, then floor and wrap. `ComplexDigits.real` converts to real coordinates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel

namespace ComplexDigits

section

variable (n : ℕ) (ι κ : Type)

def binary : ComplexDigits n (ι ⊕ κ) ≃+ ComplexDigits n ι × ComplexDigits n κ where
  toEquiv := Equiv.sumArrowEquivProdArrow ..
  map_add' _ _ := rfl

def curry : ComplexDigits n (ι × κ) ≃+ (ι → ComplexDigits n κ) where
  toEquiv := Equiv.curry ..
  map_add' _ _ := rfl

def unit : ComplexDigits n Unit ≃+ Line n :=
  AddEquiv.piUnique _

def singles : ComplexDigits n ι ≃+ (ι → ComplexDigits n Unit) :=
  AddEquiv.arrowCongr (Equiv.refl ι) (unit n).symm

variable {ι κ}

def reindex (e : ι ≃ κ) : ComplexDigits n ι ≃+ ComplexDigits n κ :=
  AddEquiv.arrowCongr e (.refl _)

def sigma (α : ι → Type) : ComplexDigits n (Sigma α) ≃+ (∀ i, ComplexDigits n (α i)) where
  toEquiv := Equiv.piCurry fun _ _ ↦ Line n
  map_add' _ _ := rfl

end

variable {n : ℕ} {ι κ : Type} {α : ι → Type}

lemma binary_apply (x : ComplexDigits n (ι ⊕ κ)) :
    binary n ι κ x = (fun i ↦ x (.inl i), fun j ↦ x (.inr j)) := rfl

lemma binary_symm_apply (x : ComplexDigits n ι × ComplexDigits n κ) :
    (binary n ι κ).symm x = Sum.elim x.1 x.2 := rfl

@[simp] lemma binary_apply_fst (x : ComplexDigits n (ι ⊕ κ)) (i) :
    (binary n ι κ x).1 i = x (.inl i) := rfl
@[simp] lemma binary_apply_snd (x : ComplexDigits n (ι ⊕ κ)) (j) :
    (binary n ι κ x).2 j = x (.inr j) := rfl

@[simp] lemma binary_symm_apply_inl (x : ComplexDigits n ι × ComplexDigits n κ) (i) :
    (binary n ι κ).symm x (.inl i) = x.1 i := rfl
@[simp] lemma binary_symm_apply_inr (x : ComplexDigits n ι × ComplexDigits n κ) (j) :
    (binary n ι κ).symm x (.inr j) = x.2 j := rfl

@[simp] lemma curry_apply (x : ComplexDigits n (ι × κ)) (i) (j) :
    curry n ι κ x i j = x (i,j) := rfl
@[simp] lemma curry_symm_apply (x : ι → ComplexDigits n κ) (p) :
    (curry n ι κ).symm x p = x p.1 p.2 := rfl

@[simp] lemma unit_apply (x : ComplexDigits n Unit) :
    unit n x = x () := rfl
@[simp] lemma unit_symm_apply (x : Line n) (u) :
    (unit n).symm x u = x := rfl

@[simp] lemma singles_apply (x : ComplexDigits n ι) (i) (u) :
    singles n ι x i u = x i := rfl
@[simp] lemma singles_symm_apply (x : ι → ComplexDigits n Unit) (i) :
    (singles n ι).symm x i = x i () := rfl

@[simp] lemma reindex_apply (e : ι ≃ κ) (x : ComplexDigits n ι) (j) :
    reindex n e x j = x (e.symm j) := rfl
@[simp] lemma reindex_symm_apply (e : ι ≃ κ) (x : ComplexDigits n κ) (i) :
    (reindex n e).symm x i = x (e i) := rfl

@[simp] lemma reindex_refl : reindex n (Equiv.refl ι) = AddEquiv.refl _ := rfl

lemma reindex_trans {β} (e : ι ≃ κ) (g : κ ≃ β) :
    reindex n (e.trans g) = (reindex n e).trans (reindex n g) := rfl

lemma reindex_symm (e : ι ≃ κ) : reindex n e.symm = (reindex n e).symm := rfl

@[simp] lemma sigma_apply (x : ComplexDigits n (Sigma α)) (i) (j) :
    sigma n α x i j = x ⟨i,j⟩ := rfl
@[simp] lemma sigma_symm_apply (x : ∀ i, ComplexDigits n (α i)) (p) :
    (sigma n α).symm x p = x p.1 p.2 := rfl

end ComplexDigits

/-! ## Floor and wrap -/

open Matrix

namespace Bits

def rd (n : ℕ) (x : ℝ) : Bits n := ↑⌊x⌋

@[simp] lemma rd_intCast (n : ℕ) (x : ℤ) : rd n x = x := by simp [rd]
@[simp] lemma rd_natCast (n : ℕ) (x : ℕ) : rd n x = x := by simp [rd]
@[simp] lemma rd_zero (n : ℕ) : rd n 0 = 0 := by simp [rd]

variable {n : ℕ}

lemma rd_val (x : Bits n) : rd n x.val = x := by rw [rd_natCast, ZMod.natCast_zmod_val]

end Bits

namespace Chip

variable {n : ℕ} {ι κ : Type}

def value (x : Chip n ι) : ι → ℝ := fun i ↦ (x i).val

@[simp] lemma value_zero : value (0 : Chip n ι) = 0 := by ext; simp [value]

def rd (n : ℕ) (x : ι → ℝ) : Chip n ι := fun i ↦ Bits.rd _ (x i)

@[simp] lemma rd_value (x : Chip n ι) : rd n (value x) = x := funext fun _ ↦ Bits.rd_val _

@[simp] lemma rd_zero (n : ℕ) : rd n (0 : ι → ℝ) = 0 :=
  funext fun _ ↦ Bits.rd_zero _

variable [Fintype κ]

/-- Matrix action on complex digit tuples in real coordinates, with floor then wrap. -/
def round (M : Matrix ι κ ℝ) (x : Chip n κ) : Chip n ι :=
  rd n (M *ᵥ value x)

lemma round_apply (M : Matrix ι κ ℝ) (x : Chip n κ) (i : ι) :
    round M x i = Bits.rd _ (∑ j, M i j * (x j).val) := rfl

@[simp] lemma round_zero (M : Matrix ι κ ℝ) :
    round M (0 : Chip n κ) = 0 := by simp [round]

@[simp] lemma round_zero_matrix (x : Chip n κ) :
    round (0 : Matrix ι κ ℝ) x = 0 := by simp [round]

@[simp] lemma round_one [DecidableEq κ] (x : Chip n κ) :
    round (1 : Matrix κ κ ℝ) x = x := by simp [round]

end Chip

namespace Line

variable {n : ℕ}

def value (x : Line n) : ℂ := ⟨x.1.val, x.2.val⟩

lemma value_re (x : Line n) : (value x).re = x.1.val := rfl
lemma value_im (x : Line n) : (value x).im = x.2.val := rfl

lemma frac_eq (x : Line n) :
    x.frac = (2 ^ n : ℝ)⁻¹ • x.value := by
  apply Complex.ext
  · rw [Complex.smul_re, value_re, smul_eq_mul, ← div_eq_inv_mul]
    rfl
  · rw [Complex.smul_im, value_im, smul_eq_mul, ← div_eq_inv_mul]
    rfl

def rd (n : ℕ) (x : ℂ) : Line n := (Bits.rd _ x.re, Bits.rd _ x.im)

@[simp] lemma rd_value (x : Line n) : rd n (value x) = x :=
  Prod.ext (Bits.rd_val _) (Bits.rd_val _)

@[simp] lemma value_zero : value (0 : Line n) = 0 := by apply Complex.ext <;> simp [value]
@[simp] lemma rd_zero (n : ℕ) : rd n 0 = 0 := by ext <;> simp [rd]

end Line

namespace ComplexDigits

variable {n : ℕ} {ι κ : Type}

def value (x : ComplexDigits n ι) : ι → ℂ := fun i ↦ (x i).value
def rd (n : ℕ) (x : ι → ℂ) : ComplexDigits n ι := fun i ↦ Line.rd n (x i)

@[simp] lemma rd_value (x : ComplexDigits n ι) : rd n (value x) = x := funext fun _ ↦ Line.rd_value _

@[simp] lemma value_zero : value (0 : ComplexDigits n ι) = 0 := funext fun _ ↦ Line.value_zero

@[simp] lemma rd_zero (n : ℕ) : rd n (0 : ι → ℂ) = 0 := funext fun _ ↦ Line.rd_zero _

section

variable [Fintype κ]

/-- Apply complex matrix on labels; floor, then wrap.
Uses unsigned representatives. In general **not additive**. -/
def round (M : Matrix ι κ ℂ) (x : ComplexDigits n κ) : ComplexDigits n ι :=
  rd n (M *ᵥ value x)

lemma round_apply (M : Matrix ι κ ℂ) (x : ComplexDigits n κ) (i : ι) :
    round M x i = Line.rd _ (∑ j, M i j * (x j).value) := rfl

@[simp] lemma round_zero (M : Matrix ι κ ℂ) :
    round M (0 : ComplexDigits n κ) = 0 := by simp [round]

@[simp] lemma round_zero_matrix (x : ComplexDigits n κ) :
    round (0 : Matrix ι κ ℂ) x = 0 := by simp [round]

@[simp] lemma round_one [DecidableEq κ] (x : ComplexDigits n κ) :
    round (1 : Matrix κ κ ℂ) x = x := by simp [round]

end

/-! ### Real coordinates -/

def real (M : Matrix ι κ ℂ) : Matrix (ι ⊕ ι) (κ ⊕ κ) ℝ :=
  fromBlocks (M.map Complex.re) (-M.map Complex.im) (M.map Complex.im) (M.map Complex.re)

/-- Reify complex coordinates. -/
def parts (ι : Type) : (ι → ℂ) ≃ₗ[ℝ] (ι ⊕ ι → ℝ) where
  toFun x := Sum.elim (fun i ↦ (x i).re) (fun i ↦ (x i).im)
  invFun y := fun i ↦ ⟨y (.inl i), y (.inr i)⟩
  left_inv _ := rfl
  right_inv _ := funext fun | .inl _ => rfl | .inr _ => rfl
  map_add' _ _ := funext fun | .inl _ => rfl | .inr _ => rfl
  map_smul' c x := funext fun
    | .inl i => Complex.smul_re c (x i)
    | .inr i => Complex.smul_im c (x i)

@[simp] lemma parts_inl (x : ι → ℂ) (i : ι) : parts ι x (.inl i) = (x i).re := rfl
@[simp] lemma parts_inr (x : ι → ℂ) (i : ι) : parts ι x (.inr i) = (x i).im := rfl

lemma parts_symm (y : ι ⊕ ι → ℝ) (i : ι) :
    (parts ι).symm y i = ⟨y (.inl i), y (.inr i)⟩ := rfl

lemma parts_value (x : ComplexDigits n ι) :
    parts ι (value x) = Chip.value (bits n ι x) :=
  funext fun | .inl _ => rfl | .inr _ => rfl

lemma bits_rd (n) (x : ι → ℂ) :
    bits n ι (rd n x) = Chip.rd n (parts ι x) :=
  funext fun | .inl _ => rfl | .inr _ => rfl

lemma parts_mulVec [Fintype κ] (M : Matrix ι κ ℂ) (x : κ → ℂ) :
    parts ι (M *ᵥ x) = real M *ᵥ parts κ x := by
  ext (_ | _) <;>
    simp [real, mulVec, dotProduct, Finset.sum_add_distrib,
      sub_eq_add_neg, add_comm]

lemma bits_round [Fintype κ] (M : Matrix ι κ ℂ) (x : ComplexDigits n κ) :
    bits n ι (round M x) = Chip.round (real M) (bits n κ x) := by
  rw [round, bits_rd, parts_mulVec, parts_value]
  rfl

@[simp] lemma real_zero : real (0 : Matrix ι κ ℂ) = 0 := by
  ext (_ | _) (_ | _) <;> simp [real]

lemma real_add (M N : Matrix ι κ ℂ) : real (M + N) = real M + real N := by
  ext (_ | _) (_ | _) <;> simp [real, add_comm]

@[simp] lemma real_one [DecidableEq ι] : real (1 : Matrix ι ι ℂ) = 1 := by
  ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [real, Matrix.one_apply, h]

lemma real_mul {τ} [Fintype κ] (M : Matrix ι κ ℂ) (N : Matrix κ τ ℂ) :
    real (M * N) = real M * real N := by
  rw [real, real, real, fromBlocks_multiply]
  congr 1
  all_goals
    ext
    simp [Matrix.mul_apply, sub_eq_add_neg, Finset.sum_add_distrib, add_comm]

end ComplexDigits

/-! ### Complex conjugation -/

def Line.bar (n : ℕ) : Line n ≃+ Line n :=
  (.prodCongr (.refl _) (AddEquiv.neg _))

def ComplexDigits.bar (n : ℕ) (ι : Type) : ComplexDigits n ι ≃+ ComplexDigits n ι :=
  AddEquiv.arrowCongr (Equiv.refl ι) (Line.bar n)

lemma Line.bar_apply {n} (x : Line n) : bar n x = (x.1,-x.2) := rfl

lemma ComplexDigits.bar_apply {n} {ι} (x : ComplexDigits n ι) (i) : bar n ι x i = Line.bar n (x i) := rfl

@[simp] lemma Line.bar_symm {n} : (bar n).symm = bar n := rfl

@[simp] lemma ComplexDigits.bar_symm {n} {ι} : (bar n ι).symm = bar n ι := rfl

@[simp] lemma Line.bar_bar {n} (x : Line n) : bar n (bar n x) = x :=
  (bar n).symm_apply_apply x

@[simp] lemma ComplexDigits.bar_bar {n} {ι} (x : ComplexDigits n ι) : bar n ι (bar n ι x) = x :=
  (bar n ι).symm_apply_apply x

end OAI.NumberTheory.Transcendence.Schanuel

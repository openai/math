module

public import OAI.Analysis.MatrixNorm.BlockDiagonal
public import OAI.Analysis.TensorNorm
public import OAI.NumberTheory.Transcendence.Schanuel.Window.DFT
public import OAI.NumberTheory.Transcendence.Shared.JetMat

/-!
# Windows on polynomial gates

Linear algebra for the mode innovations in arithmetic specialization
(Schanuel K4–5), with nilpotent shifts on the arithmetic side.

* `wind` acts by a polynomial gate on nilpotent modes (=via `jetMat`).
* `cycle` acts on cyclic modes (=FFT on circle samples).
* Winding norm bound and the cyclic/nilpotent seam.

The analytic rotation uses the cyclic calculation; the arithmetic
calculation respects the radius scores mode by mode thanks to the
nilpotent truncation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Winding

open OAI.Analysis.MatrixNorm

open Matrix Window
open scoped Polynomial Kronecker Matrix.Norms.L2Operator

variable {X Y Z : Type*}

/-- Polynomial matrix evaluated on a truncated shift of `n` modes scaled by `r`. -/
def wind (r : ℝ) (n : ℕ) (g : Matrix X Y (Polynomial ℂ)) :
    Matrix (Fin n × X) (Fin n × Y) ℂ :=
  Matrix.of fun i j => if j.1.val ≤ i.1.val then
    (g i.2 j.2).coeff (i.1.val - j.1.val) * (r:ℂ) ^ (i.1.val - j.1.val) else 0

variable (r : ℝ) (n : ℕ)

lemma wind_apply (g : Matrix X Y (Polynomial ℂ)) (i j) :
    wind r n g i j = if j.1.val ≤ i.1.val then
      (g i.2 j.2).coeff (i.1.val - j.1.val) * (r:ℂ) ^ (i.1.val - j.1.val) else 0 := rfl

lemma wind_jetMat (g : Matrix X Y (Polynomial ℂ)) :
    wind r n g = (jetMat n (g.map ((PowerSeries.rescale (r:ℂ)).comp
      Polynomial.coeToPowerSeries.ringHom))).submatrix
      (Equiv.prodComm ..) (Equiv.prodComm ..) := by
  ext i j
  simp [wind_apply, jetMat_apply, PowerSeries.coeff_rescale, mul_comm]

lemma wind_mul [Fintype Y] (g : Matrix X Y (Polynomial ℂ))
    (h : Matrix Y Z (Polynomial ℂ)) :
    wind r n (g * h) = wind r n g * wind r n h := by
  simp only [wind_jetMat, Matrix.map_mul, jetMat_mul, submatrix_mul_equiv]

lemma wind_one [DecidableEq X] :
    wind r n (1 : Matrix X X (Polynomial ℂ)) = 1 := by
  rw [wind_jetMat, Matrix.map_one _ (map_zero _) (_root_.map_one _), jetMat_one, submatrix_one_equiv]

lemma l2_dft_le : ‖dft n‖ ≤ 1 := by
  have := l2_opNorm_conjTranspose_mul_self (dft n)
  rw [dft_conjTranspose_mul] at this
  nlinarith only [this, (l2_opNorm_one_le (n:=Fin n) (K:=ℂ))]

section
variable [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

/-- Cyclic mode matrix for blocks in sample space. -/
def spin (f : Fin n → Matrix X Y ℂ) : Matrix (Fin n × X) (Fin n × Y) ℂ :=
  (dft n ⊗ₖ 1) * rowBlockDiagonal f * ((dft n)ᴴ ⊗ₖ 1)

lemma spin_mul (f : Fin n → Matrix X Y ℂ) (g : Fin n → Matrix Y Z ℂ) :
    spin n (fun j => f j * g j) = spin n f * spin n g := by
  unfold spin
  rw [rowBlockDiagonal_mul, Matrix.mul_assoc, Matrix.mul_assoc (_ * _), ← Matrix.mul_assoc
    ((dft n)ᴴ ⊗ₖ 1), ← Matrix.mul_assoc ((dft n)ᴴ ⊗ₖ 1), ← mul_kronecker_mul,
    dft_conjTranspose_mul, Matrix.mul_one, one_kronecker_one, Matrix.one_mul,
    Matrix.mul_assoc, Matrix.mul_assoc]

lemma spin_one :
    spin n (fun _ => (1 : Matrix X X ℂ)) = 1 := by
  rw [spin, rowBlockDiagonal_one, Matrix.mul_one, ← mul_kronecker_mul,
    dft_mul_conjTranspose, Matrix.mul_one, one_kronecker_one]

lemma spin_norm_le (f : Fin n → Matrix X Y ℂ) : ‖spin n f‖ ≤ ‖f‖ := by
  rw [spin]
  apply (l2_opNorm_mul ..).trans
  nth_rw 1 [← mul_one ‖f‖]
  apply mul_le_mul _ _ (norm_nonneg _) (norm_nonneg _)
  · apply (l2_opNorm_mul ..).trans
    rw [l2_opNorm_kronecker, l2_norm_rowBlockDiagonal]
    exact mul_le_of_le_one_left (norm_nonneg _) <|
      (mul_le_of_le_one_left (norm_nonneg _) (l2_dft_le _)).trans l2_opNorm_one_le
  · rw [l2_opNorm_kronecker, l2_opNorm_conjTranspose]
    exact (mul_le_of_le_one_left (norm_nonneg _) (l2_dft_le _)).trans l2_opNorm_one_le

lemma spin_apply (f : Fin n → Matrix X Y ℂ) (i j) :
    spin n f i j = (dft n * diagonal (fun k => f k i.2 j.2) * (dft n)ᴴ) i.1 j.1 := by
  rw [spin, Matrix.mul_apply, Matrix.mul_apply]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, rowBlockDiagonal_apply,
    one_apply, diagonal_apply]

/-- Cyclic mode matrix for a polynomial matrix. -/
def loop (g : Matrix X Y (Polynomial ℂ)) :
    Matrix (Fin n × X) (Fin n × Y) ℂ :=
  spin n fun j => g.map (Polynomial.evalRingHom (r * (sample j : ℂ)))

lemma loop_mul (g : Matrix X Y (Polynomial ℂ)) (h : Matrix Y Z (Polynomial ℂ)) :
    loop r n (g * h) = loop r n g * loop r n h := by
  simp only [loop, Matrix.map_mul, spin_mul]

lemma loop_one : loop r n (1 : Matrix X X (Polynomial ℂ)) = 1 := by
  simp only [loop, Matrix.map_one _ (map_zero _) (_root_.map_one _), spin_one]

lemma loop_norm_le (g : Matrix X Y (Polynomial ℂ)) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ z : Circle, ‖g.map (Polynomial.evalRingHom (r * (z : ℂ)))‖ ≤ b) :
    ‖loop r n g‖ ≤ b :=
  (spin_norm_le ..).trans <| (pi_norm_le_iff_of_nonneg hb).mpr fun _ => h _

lemma loop_apply (g : Matrix X Y (Polynomial ℂ)) (i j)
    (h : (g i.2 j.2).natDegree < n) :
    loop r n g i j = (g i.2 j.2).coeff (i.1 - j.1 : Fin n).val *
      (r:ℂ) ^ (i.1 - j.1 : Fin n).val := by
  let : NeZero n := ⟨i.1.pos.ne'⟩
  have hd :
      diagonal (fun l : Fin n => g.map (Polynomial.evalRingHom (r * (sample l : ℂ))) i.2 j.2)
      = ∑ k : Fin n, ((g i.2 j.2).coeff k.val * (r:ℂ) ^ k.val) •
        diagonal (fun l => (sample l : ℂ) ^ k.val) := by
    ext a b
    by_cases e : a=b
    · subst b
      simp only [Matrix.sum_apply, Matrix.smul_apply, diagonal_apply_eq, Matrix.map_apply,
        Polynomial.coe_evalRingHom, smul_eq_mul, Polynomial.eval_eq_sum_range' h]
      simp_rw [mul_pow, ← mul_assoc]
      exact (Fin.sum_univ_eq_sum_range (fun k => _ * (sample a : ℂ) ^ k) n).symm
    · simp [Matrix.sum_apply, e]
  have hv (k : Fin n) : i.1 - k = j.1 ↔ k = i.1 - j.1 := by
    rw [sub_eq_iff_eq_add, eq_sub_iff_add_eq, eq_comm, add_comm]
  rw [loop, spin_apply, hd]
  simp [Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply, dft_mul_diag_pow_mul_conjTranspose, hv]

lemma off_seam (g : Matrix X Y (Polynomial ℂ)) (i j) (h :
    (g i.2 j.2).natDegree ≤ i.1.val ∨
    j.1.val + (g i.2 j.2).natDegree < n) :
    loop r n g i j = wind r n g i j := by
  have d : (g i.2 j.2).natDegree < n := by omega
  rw [loop_apply _ _ _ _ _ d, wind_apply]
  split
  next hij => rw [Fin.sub_val_of_le hij]
  next hij =>
    rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt
      (show (g i.2 j.2).natDegree < n - j.1.val + i.1.val by omega), zero_mul]

/-- Compress a larger loop. -/
lemma wind_norm_le (g : Matrix X Y (Polynomial ℂ)) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ z : Circle, ‖g.map (Polynomial.evalRingHom (r * (z : ℂ)))‖ ≤ b) :
    ‖wind r n g‖ ≤ b := by
  let d := Finset.univ.sup (fun a : X × Y => (g a.1 a.2).natDegree)
  let f : Fin n → Fin (n+d) := Fin.castAdd d
  have hf : Function.Injective f := fun i j h => Fin.ext (congrArg (@Fin.val (n+d)) h)
  suffices wind r n g = (loop r (n+d) g).submatrix (Prod.map f id) (Prod.map f id) by
    rw [this]
    exact (l2_opNorm_submatrix_le (hf.prodMap Function.injective_id)
        (hf.prodMap Function.injective_id) _).trans (loop_norm_le r _ g hb h)
  ext i j
  symm
  have hd : (g i.2 j.2).natDegree ≤ d :=
    Finset.le_sup (f := fun a : X × Y => (g a.1 a.2).natDegree) (Finset.mem_univ (i.2,j.2))
  exact off_seam r (n+d) g (Prod.map f id i) (Prod.map f id j)
    (Or.inr (Nat.add_lt_add_of_lt_of_le j.1.isLt hd))

end

/-- Relative gate is identity off seam strip, in either set of indices. -/
lemma off_seam_relative [Fintype X] [DecidableEq X] (g h : Matrix X X (Polynomial ℂ))
    (gh : g * h = 1) (d : ℕ)
    (hg : ∀ x y, (g x y).natDegree ≤ d)
    (hh : ∀ x y, (h x y).natDegree ≤ d)
    (i j : Fin n × X)
    (hs : d ≤ i.1.val ∨ j.1.val + d < n) :
    (loop r n g * wind r n h) i j = (1 : Matrix _ _ ℂ) i j := by
  rcases hs with row|col
  · rw [← wind_one r n, ← gh, wind_mul, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by
      rw [off_seam r n g i k (Or.inl ((hg ..).trans row))]
  · rw [← loop_one r n, ← gh, loop_mul, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by
      rw [off_seam r n h k j (Or.inr ((Nat.add_le_add_left (hh ..) _).trans_lt col))]

/-- Winding commutes with forward nilpotent mode translation. -/
lemma slide_mul_wind [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]
    (p : ℕ) (M : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i j, M i j = if i.val = j.val + p then 1 else 0)
    (g : Matrix X Y (Polynomial ℂ)) :
    (M ⊗ₖ 1) * wind r n g = wind r n g * (M ⊗ₖ 1) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, one_apply, h, wind_apply]
  by_cases hle : j.val + p ≤ i.val
  · rw [Finset.sum_eq_single_of_mem (⟨i.val - p, by omega⟩ : Fin n) (Finset.mem_univ _),
        Finset.sum_eq_single_of_mem (⟨j.val + p, by omega⟩ : Fin n) (Finset.mem_univ _)]
    · simp only [Fin.le_iff_val_le_val]
      split_ifs <;> try omega
      rw [show i.val - p - j.val = i.val - (j.val+p) by omega]
    · intro k _ hk
      simp only [Ne, Fin.ext_iff] at hk
      rw [ite_eq_right hk]
    · intro k _ hk
      simp only [Ne, Fin.ext_iff] at hk
      split_ifs <;> first | rfl | omega
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero] <;> intro k _ <;>
      split_ifs <;> first | rfl | omega

end OAI.NumberTheory.Transcendence.Schanuel.Winding

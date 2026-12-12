module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Pascal
public import OAI.NumberTheory.Transcendence.Shared.Grid.Vandermonde
public import OAI.NumberTheory.Transcendence.Shared.MatOp

/-!
# A moment-code degeneration

Move labels can act as pure translations on a suitable score assigned to
the positions. The positions used for input are chosen so the score is
injective there. Decode at destination by the first `n` moments of the
score, scaled by parameter `ξ`; encode by the inverse transform at
the input positions. Then each move induces precisely a triangular
Pascal matrix, degenerating simultaneously to identity at `ξ = 0`.
Encoder may be singular at zero, but not on the unit circle.

Here we give the linear algebra.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Moment

open scoped Matrix Matrix.Norms.Operator
open Seed Grid

variable {U V S : Type*}

/-! ## Function incidence matrices -/

section

variable {R T : Type*}

open Classical in
def send (R : Type*) [Zero R] [One R] (f : U → V) : Matrix V U R :=
  (1 : Matrix V V R).submatrix id f

open Classical in
def read (R : Type*) [Zero R] [One R] (f : U → V) : Matrix U V R :=
  (1 : Matrix V V R).submatrix f id

section
variable (R) [Zero R] [One R] [DecidableEq V]

theorem send_eq (f : U → V) : send R f = (1 : Matrix V V R).submatrix id f := by
  unfold send; congr!

theorem read_eq (f : U → V) : read R f = (1 : Matrix V V R).submatrix f id := by
  unfold read; congr!

theorem send_apply (f : U → V) (y x) : send R f y x = if y = f x then 1 else 0 := by
  rw [send_eq]; exact Matrix.one_apply

theorem read_apply (f : U → V) (x y) : read R f x y = if f x = y then 1 else 0 := by
  rw [read_eq]; exact Matrix.one_apply

end

section
variable [Semiring R]

theorem send_map [Semiring T] (f : U → V) (g : R →+* T) :
    (send R f).map g = send T f := by
  classical
  exact Matrix.ext fun _ _ ↦ by
    rw [Matrix.map_apply, send_apply, send_apply, apply_ite g, map_one, map_zero]

theorem read_map [Semiring T] (f : U → V) (g : R →+* T) :
    (read R f).map g = read T f := by
  classical
  exact Matrix.ext fun _ _ ↦ by
    rw [Matrix.map_apply, read_apply, read_apply, apply_ite g, map_one, map_zero]

variable [Fintype V]

theorem mul_send (A : Matrix S V R) (f : U → V) :
    A * send R f = A.submatrix id f := by
  classical
  exact Matrix.ext fun _ _ ↦ by simp [Matrix.mul_apply, send_apply]

theorem read_mul (f : U → V) (A : Matrix V S R) :
    read R f * A = A.submatrix f id := by
  classical
  exact Matrix.ext fun _ _ ↦ by simp [Matrix.mul_apply, read_apply]

theorem read_send [DecidableEq U] {f : U → V} (hf : Function.Injective f) :
    read R f * send R f = 1 := by
  classical
  rw [mul_send]
  exact Matrix.ext fun _ _ ↦ by simp [read_apply, Matrix.one_apply, hf.eq_iff]

end

variable (R) [Fintype U] [Fintype V] [SeminormedRing R] [NormOneClass R]

theorem norm_send {f : U → V} (hf : Function.Injective f) : ‖send R f‖ ≤ 1 := by
  classical
  rw [send_eq]
  exact (Matrix.opNorm_submatrix_le _ _ hf).trans Matrix.opNorm_one_le

theorem norm_read (f : U → V) : ‖read R f‖ ≤ 1 := by
  classical
  rw [read_eq]
  exact (Matrix.opNorm_submatrix_le _ _ Function.injective_id).trans Matrix.opNorm_one_le

end

/-! ## Encoder and decoder -/

variable (n : ℕ)

/-- Degree-axis dilation. -/
def dil (ξ : ℂ) : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i ↦ ξ ^ i.val

def decoder (h : U → ℂ) (ξ : ℂ) : Matrix (Fin n) U ℂ :=
  dil n ξ * (vander n h)ᵀ

def encoder [Fintype S] (h : S → ℂ) (ξ : ℂ) : Matrix S (Fin n) ℂ :=
  (lagrange n h)ᵀ * dil n ξ⁻¹

/-- Encoder deployed on selected starts. -/
def deploy [Fintype S] (start : S → U) (h : U → ℂ) (ξ : ℂ) : Matrix U (Fin n) ℂ :=
  send ℂ start * encoder n (h ∘ start) ξ

theorem decoder_apply (h : U → ℂ) (ξ : ℂ) (i : Fin n) (x) :
    decoder n h ξ i x = (ξ * h x) ^ i.val := by
  rw [decoder, dil, Matrix.diagonal_mul, Matrix.transpose_apply, vander_apply, mul_pow]

theorem norm_dil {ξ : ℂ} (hξ : ‖ξ‖ = 1) : ‖dil n ξ‖ ≤ 1 := by
  rw [dil, Matrix.linfty_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by simp [hξ]

theorem norm_decoder [Fintype U] (h : U → ℂ) {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    ‖decoder n h ξ‖ ≤ ‖(vander n h)ᵀ‖ :=
  (Matrix.linfty_opNorm_mul ..).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_dil n hξ))

theorem dil_mul_inv {ξ : ℂ} (hξ : ξ ≠ 0) : dil n ξ * dil n ξ⁻¹ = 1 := by
  simp only [dil, Matrix.diagonal_mul_diagonal, ← mul_pow, mul_inv_cancel₀ hξ, one_pow]
  exact Matrix.diagonal_one

theorem decoder_send [Fintype V] (h : V → ℂ) (ξ : ℂ) (f : S → V) :
    decoder n h ξ * send ℂ f = decoder n (h ∘ f) ξ := by
  rw [mul_send]
  exact Matrix.ext fun _ _ ↦ by simp [decoder_apply]

theorem decoder_shift {h h' : S → ℂ} {g : ℂ} (hg : ∀ x, h' x = h x + g) (ξ : ℂ) :
    decoder n h' ξ = (translateMat n n (ξ * g))ᵀ * decoder n h ξ := by
  have h0 (z : ℂ) (i) : z ^ i = pascal z 0 i := by simp [pascal]
  apply Matrix.ext
  intro i x
  rw [decoder_apply, hg, mul_add, h0, pascal_add, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Matrix.transpose_apply, translateMat_eq_pascal, decoder_apply, h0, mul_comm]

variable [Fintype S]

theorem norm_encoder (h : S → ℂ) {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    ‖encoder n h ξ‖ ≤ ‖(lagrange n h)ᵀ‖ :=
  (Matrix.linfty_opNorm_mul ..).trans (mul_le_of_le_one_right (norm_nonneg _)
    (norm_dil n (by simp [hξ])))

theorem norm_deploy [Fintype U] {start : S → U} (hs : Function.Injective start)
    (h : U → ℂ) {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    ‖deploy n start h ξ‖ ≤ ‖(lagrange n (h ∘ start))ᵀ‖ :=
  (Matrix.linfty_opNorm_mul ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_send ℂ hs)).trans (norm_encoder n _ hξ))

variable {n} {ξ : ℂ}

theorem inverse (hn : n ≤ Fintype.card S) {h : S → ℂ} (hh : Function.Injective h)
    (hξ : ξ ≠ 0) : decoder n h ξ * encoder n h ξ = 1 := by
  rw [decoder, encoder, Matrix.mul_assoc, ← Matrix.mul_assoc (vander n h)ᵀ,
    ← Matrix.transpose_mul, lagrange_mul_vander_of_le hn hh, Matrix.transpose_one,
    Matrix.one_mul, dil_mul_inv n hξ]

theorem via_send [Fintype V] (hn : n ≤ Fintype.card S)
    {h : S → ℂ} (hh : Function.Injective h)
    {h' : V → ℂ} {dest : S → V} {g : ℂ} (hg : ∀ x, h' (dest x) = h x + g)
    (hξ : ξ ≠ 0) :
    decoder n h' ξ * send ℂ dest * encoder n h ξ = (translateMat n n (ξ * g))ᵀ := by
  rw [decoder_send, decoder_shift n (h' := h' ∘ dest) hg, Matrix.mul_assoc, inverse hn hh hξ,
    Matrix.mul_one]

/-- Encoder/decoder identity when `A` moves start basis columns to the
destination basis. It suffices to check that its restriction
`A * send ℂ start` is the function matrix of `dest`. -/
theorem via_move [Fintype U] [Fintype V] (hn : n ≤ Fintype.card S)
    {start : S → U} {h : U → ℂ} (hh : Function.Injective (h ∘ start))
    {A : Matrix V U ℂ} {dest : S → V} (hA : A * send ℂ start = send ℂ dest)
    {h' : V → ℂ} {g : ℂ} (hg : ∀ x, h' (dest x) = h (start x) + g)
    (hξ : ξ ≠ 0) :
    decoder n h' ξ * A * deploy n start h ξ = (translateMat n n (ξ * g))ᵀ := by
  rw [deploy, ← Matrix.mul_assoc, Matrix.mul_assoc _ A, hA]
  exact via_send hn hh hg hξ

end OAI.NumberTheory.Transcendence.CurvePeriods.Moment

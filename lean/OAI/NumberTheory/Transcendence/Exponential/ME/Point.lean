module

public import OAI.NumberTheory.Transcendence.Exponential.ME.Hecke
public import OAI.NumberTheory.Transcendence.Exponential.ME.Test

/-! # Scaled points and Hecke tuples

Evaluate modular forms at a pair (τ, s), meaning the value at τ scaled by
s^weight. The action of a positive determinant matrix uses
s ↦ s det(M)/(cτ+d); for a Hecke representative s ↦ sa.

Three scaled coordinates A (E₄), B (E₆), C (completed E₂) are invariant
under SL(2, ℤ). For each Hecke representative we use the tuple
  (A', B', C' - n C)
where n is the determinant, primes indicate the new scaled point. This
subtraction makes the third coordinate holomorphic (completion terms cancel).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

local notation "ω" => 2 * π * I

def corr (z : ℍ) : ℂ := (12 * (ω)⁻¹) / (2 * I * z.im)

/-- Completed E₂. -/
def starE (z : ℍ) : ℂ := E2 z + corr z

lemma im_smul_SL (γ : SL(2, ℤ)) (z : ℍ) :
    (γ • z).im = z.im / normSq (denom γ z) := by
  simpa using z.im_smul_eq_div_normSq (γ : GL (Fin 2) ℝ)

lemma transform_starE (γ : SL(2, ℤ)) (z : ℍ) :
    starE (γ • z) = denom γ z ^ 2 * starE z := by
  have hc : (starRingEnd ℂ) (denom γ z) =
      denom γ z - (γ 1 0 : ℂ) * (2 * I * z.im) := by
    have h := Complex.sub_conj (z : ℂ)
    push_cast at h
    rw [denom_SL, map_add, map_mul, map_intCast, map_intCast]
    change _ = (γ 1 0 : ℂ) * z + γ 1 1 - γ 1 0 * (2 * I * (z : ℂ).im)
    linear_combination -(γ 1 0 : ℂ) * h
  have hz : (z.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr z.im_ne_zero
  rw [starE, starE, transform_E2, corr, corr, im_smul_SL, ofReal_div,
    ← mul_conj, hc, ← mul_div_assoc, div_div_eq_mul_div]
  field_simp [two_pi_I_ne_zero, I_ne_zero]
  ring

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℤ

private lemma det_castMatrix (M : Mat) :
    (M.map (Int.castRingHom ℝ)).det = (M.det : ℝ) :=
  ((Int.castRingHom ℝ).map_det M).symm

def realGL (M : Mat) (hM : 0 < M.det) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (M.map (Int.castRingHom ℝ))
    (by rw [det_castMatrix]; exact_mod_cast hM.ne')

section

variable (M : Mat) (hM : 0 < M.det)

lemma realGL_val :
    (realGL M hM).val = M.map (Int.castRingHom ℝ) := rfl

lemma realGL_pos : 0 < (realGL M hM).det.val := by
  change 0 < (realGL M hM).val.det
  rw [realGL_val, det_castMatrix]
  exact_mod_cast hM

lemma denom_realGL (z : ℂ) :
    denom (realGL M hM) z = (M 1 0 : ℂ) * z + M 1 1 := by
  simp [denom, realGL_val]

lemma coe_smul_realGL (z : ℍ) :
    ↑(realGL M hM • z) =
      ((M 0 0 : ℂ) * z + M 0 1) / ((M 1 0 : ℂ) * z + M 1 1) := by
  rw [coe_smul_of_det_pos (realGL_pos M hM), denom_realGL]
  simp [num, realGL_val]

end

lemma realGL_mul {M N : Mat} (hM : 0 < M.det) (hN : 0 < N.det)
    (h : 0 < (M * N).det) : realGL (M * N) h = realGL M hM * realGL N hN :=
  Units.ext Matrix.map_mul

/-- A scaled point. -/
@[ext]
structure Point where
  z : ℍ
  s : ℂ

namespace Point

variable (P : Point)

/-- Scaled values of E₄, E₆ and completed E₂. -/
def A := P.s ^ 4 * E₄ P.z
def B := P.s ^ 6 * E₆ P.z
def C := P.s ^ 2 * starE P.z

def move (M : Mat) (hM : 0 < M.det) : Point :=
  ⟨realGL M hM • P.z, P.s * M.det / denom (realGL M hM) P.z⟩

lemma move_mul {M N : Mat} (hM : 0 < M.det) (hN : 0 < N.det)
    (h : 0 < (M * N).det) :
    P.move (M * N) h = (P.move N hN).move M hM := by
  have hd : denom (realGL M hM * realGL N hN) P.z =
      denom (realGL M hM) (realGL N hN • P.z : ℍ) * denom (realGL N hN) P.z := by
    rw [denom_cocycle _ _ P.z.im_ne_zero, coe_smul_of_det_pos (realGL_pos N hN)]
  unfold move
  rw [realGL_mul hM hN, mul_smul, hd, Matrix.det_mul, Int.cast_mul]
  congr 1
  ring

def slash (γ : SL(2, ℤ)) := P.move γ.val (by simp)

lemma slash_z (γ : SL(2, ℤ)) : (P.slash γ).z = γ • P.z := rfl

lemma slash_s (γ : SL(2, ℤ)) : (P.slash γ).s = P.s / denom γ P.z := by
  change P.s * γ.val.det / denom γ P.z = _
  rw [γ.det_coe, Int.cast_one, mul_one]

lemma slash_A (γ : SL(2, ℤ)) : (P.slash γ).A = P.A := by
  rw [A, slash_z, slash_s, transform_E4, A]
  field_simp [denom_ne_zero]

lemma slash_B (γ : SL(2, ℤ)) : (P.slash γ).B = P.B := by
  rw [B, slash_z, slash_s, transform_E6, B]
  field_simp [denom_ne_zero]

lemma slash_C (γ : SL(2, ℤ)) : (P.slash γ).C = P.C := by
  rw [C, slash_z, slash_s, transform_starE, C]
  field_simp [denom_ne_zero]

end Point

variable {n : ℕ}

lemma mat_pos (h : Hecke n) : 0 < h.mat.det := by rw [h.det]; exact_mod_cast h.pos

/-- Hecke neighbor on ℍ. -/
def heckeZ (h : Hecke n) (z : ℍ) := realGL h.mat (mat_pos h) • z

lemma coe_heckeZ (h : Hecke n) (z : ℍ) :
    (heckeZ h z : ℂ) = ((h.a : ℂ) * z + h.b) / h.d := by
  rw [heckeZ, coe_smul_realGL]
  simp [Hecke.mat]

lemma im_heckeZ (h : Hecke n) (z : ℍ) :
    (heckeZ h z).im = h.a * z.im / h.d := by
  rw [← coe_im, coe_heckeZ]
  simp

lemma coe_high (hn : 0 < n) (z : ℍ) :
    (heckeZ (Hecke.high hn) z : ℂ) = n * z := by
  simp [coe_heckeZ, Hecke.high_a, Hecke.high_b, Hecke.high_d]

lemma im_high (hn : 0 < n) (z : ℍ) :
    (heckeZ (Hecke.high hn) z).im = n * z.im := by
  simp [im_heckeZ, Hecke.high_a, Hecke.high_d]

lemma holo_heckeZ (h : Hecke n) : MDiff (heckeZ h) :=
  mdifferentiable_smul (realGL_pos _ _)

abbrev Tuple := Fin 3 → ℂ

namespace Point

variable (P : Point)

def step (h : Hecke n) := P.move h.mat (mat_pos h)

lemma step_z (h : Hecke n) : (P.step h).z = heckeZ h P.z := rfl

lemma step_s (h : Hecke n) : (P.step h).s = h.a * P.s := by
  have hd : denom (realGL h.mat (mat_pos h)) P.z = h.d := by
    rw [denom_realGL]; simp [Hecke.mat]
  have he : (n : ℂ) = h.a * (h.d : ℂ) := by exact_mod_cast h.ad.symm
  dsimp only [step, move]
  rw [hd, h.det, Int.cast_natCast, he, div_eq_iff (by exact_mod_cast h.d_pos.ne')]
  ring

/-- Hecke tuple. -/
def tup (h : Hecke n) : Tuple := ![(P.step h).A, (P.step h).B, (P.step h).C - n * P.C]

lemma slash_tup (γ : SL(2, ℤ)) (h : Hecke n) :
    (P.slash γ).tup h = P.tup (Hecke.perm n γ h) := by
  let h' := Hecke.perm n γ h
  obtain ⟨δ, hδ⟩ := Hecke.perm_spec γ h
  have he : (P.slash γ).step h = (P.step h').slash δ := by
    unfold step slash
    rw [← move_mul _ _ _ (by simpa using mat_pos h),
      ← move_mul _ _ _ (by simpa using mat_pos h')]
    congr 1
  rw [tup, he, slash_A, slash_B, slash_C, slash_C]
  rfl

lemma tup_zero (h : Hecke n) : P.tup h 0 = (P.step h).A := rfl

lemma tup_one (h : Hecke n) : P.tup h 1 = (P.step h).B := rfl

lemma tup_two (h : Hecke n) : P.tup h 2 = (P.step h).C - n * P.C := rfl

lemma corr_step (h : Hecke n) :
    (P.step h).s ^ 2 * corr (P.step h).z = n * (P.s ^ 2 * corr P.z) := by
  rw [step_z, step_s, corr, im_heckeZ, corr]
  have ha : (h.a : ℂ) ≠ 0 := by exact_mod_cast h.a_pos.ne'
  have he : (n : ℂ) = h.a * (h.d : ℂ) := by exact_mod_cast h.ad.symm
  push_cast
  rw [he]
  field_simp

/-- Cancellation of completions. -/
lemma tup_two_holo (h : Hecke n) :
    P.tup h 2 = (P.step h).s ^ 2 * E2 (P.step h).z - n * (P.s ^ 2 * E2 P.z) := by
  rw [tup_two, C, C, starE, starE]
  linear_combination P.corr_step h

def rescale (c : ℂ) : Point := ⟨P.z, c * P.s⟩

lemma rescale_A (c : ℂ) : (P.rescale c).A = c ^ 4 * P.A := by
  simp [A, rescale, mul_pow, mul_assoc]
lemma rescale_B (c : ℂ) : (P.rescale c).B = c ^ 6 * P.B := by
  simp [B, rescale, mul_pow, mul_assoc]
lemma rescale_C (c : ℂ) : (P.rescale c).C = c ^ 2 * P.C := by
  simp [C, rescale, mul_pow, mul_assoc]

lemma rescale_step (c : ℂ) (h : Hecke n) :
    (P.rescale c).step h = (P.step h).rescale c := by
  refine Point.ext (by rw [step_z]; simp [rescale, step_z]) ?_
  simp only [step_s, rescale]
  exact mul_left_comm _ _ _

/-- An arbitrary positive determinant matrix gives one of the same tuples. -/
lemma move_eq_slash_step (M : Mat) (hM : 0 < M.det) (he : M.det = n) :
    ∃ (h : Hecke n) (γ : SL(2, ℤ)), P.move M hM = (P.step h).slash γ := by
  have hn : 0 < n := by omega
  obtain ⟨γ, h, rfl⟩ := Hecke.factor M hn he
  exact ⟨h, γ, move_mul ..⟩

end Point
end OAI.NumberTheory.Transcendence.Exponential.ME.Modular

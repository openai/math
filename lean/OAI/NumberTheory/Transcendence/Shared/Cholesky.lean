module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Smooth Cholesky factorization -/

noncomputable section
namespace OAI.NumberTheory.Transcendence

open Matrix
open scoped Matrix.Norms.Elementwise

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ

namespace Cholesky

-- Current positive residual form, vanishing outside remaining indices
private structure Residual (s : Finset ι) (P : M) : Prop where
  sym (j k) : P j k = P k j
  zero (j k) (hj : j ∉ s) : P j k = 0
  pos (x : ι → ℝ) (j) (hj : j ∈ s) (hne : x j ≠ 0) : 0 < x ⬝ᵥ (P *ᵥ x)

private def row (i : ι) (P : M) (j : ι) := P i j / √(P i i)

private def step (i : ι) (P : M) := P - vecMulVec (row i P) (row i P)

variable {s : Finset ι} {P : Matrix ι ι ℝ} {i : ι}

private theorem Residual.diag (h : Residual s P) (hi : i ∈ s) : 0 < P i i := by
  simpa using h.pos (Pi.single i 1) i hi (by simp)

private theorem Residual.next (h : Residual (insert i s) P) (hi : i ∉ s) :
    Residual s (step i P) := by
  have hd := h.diag (Finset.mem_insert_self ..)
  have hi0 (k) : (step i P) i k = 0 := by
    rw [step, Matrix.sub_apply, vecMulVec_apply, row, row, div_mul_div_comm,
      Real.mul_self_sqrt hd.le, mul_div_cancel_left₀ _ hd.ne', sub_self]
  constructor
  · intro j k
    rw [step, Matrix.sub_apply, vecMulVec_apply, Matrix.sub_apply, vecMulVec_apply, h.sym j k, mul_comm]
  · intro j k hj
    by_cases hj' : j = i
    · exact hj'.symm ▸ hi0 k
    have hz := h.zero j k (by simp [hj, hj'])
    have hi : P i j = 0 := (h.sym ..).trans (h.zero j i (by simp [hj, hj']))
    simp [step, vecMulVec_apply, row, hz, hi]
  · intro x j hj hne
    let a := row i P ⬝ᵥ x
    let y := x - (a / √(P i i)) • Pi.single i 1
    have py : P *ᵥ y = step i P *ᵥ x := by
      rw [step, sub_mulVec, vecMulVec_mulVec]
      dsimp only [y]
      rw [mulVec_sub, mulVec_smul, mulVec_single_one]
      congr 1
      funext k
      change a / √(P i i) * P k i = (P i k / √(P i i)) * a
      rw [h.sym k i]
      ring
    have hji : j ≠ i := by rintro rfl; exact hi hj
    have hp := h.pos y j (Finset.mem_insert_of_mem hj) (by simp [y, hji, hne])
    rw [py] at hp
    have he : (step i P *ᵥ x) i = 0 := by simp [mulVec, dotProduct, hi0]
    simpa [y, sub_dotProduct, smul_dotProduct, he] using hp

omit [DecidableEq ι] in
private theorem cd_row (hd : 0 < P i i) (j) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun Q => row i Q j) P := by
  have cd (j) : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun Q : M => Q i j) P :=
    contDiffAt_pi.mp (contDiffAt_pi.mp contDiffAt_id i) j
  exact (cd j).div ((cd i).sqrt hd.ne') (Real.sqrt_pos.2 hd).ne'

private theorem aux (s : Finset ι) :
    ∃ f : M → M, ∀ P, Residual s P →
      ContDiffAt ℝ (↑(⊤ : ℕ∞)) f P ∧
      ∀ j k, ∑ i ∈ s, f P i j * f P i k = P j k := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, fun P h => ⟨contDiffAt_const,
      fun j k => by rw [Finset.sum_empty, h.zero j k (by simp)]⟩⟩
  | @insert i s hi ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨fun P => of fun r j => if r = i then row i P j else g (step i P) r j, fun P hp => ?_⟩
    obtain ⟨cd, eq⟩ := hg _ (hp.next hi)
    have hd := hp.diag (Finset.mem_insert_self ..)
    have cd' : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (step i) P :=
      contDiffAt_id.sub (contDiffAt_pi.mpr fun j => contDiffAt_pi.mpr fun k =>
        (cd_row hd j).mul (cd_row hd k))
    constructor
    · refine contDiffAt_pi.mpr fun r => contDiffAt_pi.mpr fun j => ?_
      simp only [of_apply]
      by_cases e : r = i
      · simp only [ite_eq_left e]; exact cd_row hd j
      · simp only [ite_eq_right e]
        exact contDiffAt_pi.mp (contDiffAt_pi.mp (cd.comp P cd') r) j
    · intro j k
      simp only [Finset.sum_insert hi, of_apply, ↓reduceIte]
      rw [← eq_sub_iff_add_eq', ← vecMulVec_apply, ← Matrix.sub_apply]
      change _ = step i P j k
      rw [← eq]
      exact Finset.sum_congr rfl fun r hr => by
        have e : r ≠ i := by rintro rfl; exact hi hr
        simp only [ite_eq_right e]

omit [DecidableEq ι] in
private theorem factor :
    ∃ f : M → M, ∀ P : M, P.PosDef →
      ContDiffAt ℝ (↑(⊤ : ℕ∞)) f P ∧ (f P)ᵀ * f P = P := by
  classical
  obtain ⟨f, hf⟩ := aux (Finset.univ : Finset ι)
  refine ⟨f, fun P hp => ?_⟩
  have he : Residual Finset.univ P := by
    constructor
    · exact fun j k => by simpa using hp.isHermitian.apply k j
    · simp
    · intro x j _ hj
      have hx : x ≠ 0 := by rintro rfl; exact hj rfl
      simpa using hp.dotProduct_mulVec_pos hx
  obtain ⟨cd,eq⟩ := hf P he
  exact ⟨cd, Matrix.ext eq⟩

end Cholesky

/-- A smooth choice of frame on positive definite matrices by triangular factorization
(ordering fixed internally). -/
public def cholesky : M → M := Cholesky.factor.choose

omit [DecidableEq ι]

public theorem contDiffAt_cholesky {P : M} (hp : P.PosDef) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) cholesky P :=
  (Cholesky.factor.choose_spec P hp).1

public theorem cholesky_gram {P : M} (hp : P.PosDef) :
    (cholesky P)ᵀ * cholesky P = P :=
  (Cholesky.factor.choose_spec P hp).2

end OAI.NumberTheory.Transcendence

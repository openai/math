module

public import OAI.NumberTheory.RankCircuits.Spectral.Exterior.Fiber
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral.Exterior

open EC Matrix

variable {ι : Type*} [Fintype ι] {T : Theta}
    {D : Matrix ι ι ℤ} {z : ι → Z} {v : ι → ℤ}

/-- Enough depth to subtract direction `v` with degree `d`. -/
def Deep (D : Matrix ι ι ℤ) (d : ℤ) (v : ι → ℤ) : Prop :=
  ∀ w ≠ (0 : ι → ℤ), (v ⬝ᵥ w)^2 * d < (D *ᵥ w) ⬝ᵥ w

private theorem dual_dir {d} (h : Deep D d v) (hv : v ≠ 0) (hd : 0 < d) :
    ∃ w ≠ (0 : ι → ℤ), 0 < v ⬝ᵥ w ∧ ∃ c : ℤ, D *ᵥ w = c • v := by
  classical
  have pos w (hw : w ≠ (0 : ι → ℤ)) : 0 < (D *ᵥ w) ⬝ᵥ w :=
    lt_of_le_of_lt (by positivity) (h w hw)
  have det : D.det ≠ 0 := by
    intro e
    obtain ⟨w, hw, dw⟩ := exists_mulVec_eq_zero_iff.mpr e
    simpa [dw] using pos w hw
  let w := D.det • D.cramer v
  have dw : D *ᵥ w = D.det^2 • v := by
    rw [show w = _ from rfl, mulVec_smul, mulVec_cramer, sq, mul_smul]
  have hw : w ≠ 0 := by
    intro e
    rw [e, mulVec_zero] at dw
    exact smul_ne_zero (pow_ne_zero 2 det) hv dw.symm
  refine ⟨w, hw, ?_, _, dw⟩
  have p := pos w hw
  rw [dw, smul_dotProduct, smul_eq_mul] at p
  exact pos_of_mul_pos_right p (sq_nonneg _)

/-- Pencil trick for rank-one factor on a product. -/
theorem pencil_trick {d r} {s t : Z → ℂ} (hs : T.Sec d r s) (ht : T.Sec d r t)
    (cover : ∀ x, s x ≠ 0 ∨ t x ≠ 0) (hd : 0 < d)
    (sym : D.IsSymm) (deep : Deep D d v)
    {F} (hF : Sec T (d • vecMulVec v v + D) (tens v r + z) F) :
    ∃ U V, Sec T D z U ∧ Sec T D z V ∧
      F = (fun x => s (pair v x)) * U + (fun x => t (pair v x)) * V := by
  by_cases hv : v = 0
  · subst v
    simp only [zero_vecMulVec, smul_zero, tens_zero_left, zero_add] at hF
    rcases cover 0 with h | h
    · refine ⟨_, _, hF.smul (s 0)⁻¹, sec_zero, ?_⟩
      funext x; simp [h]
    · refine ⟨_, _, sec_zero, hF.smul (t 0)⁻¹, ?_⟩
      funext x; simp [h]
  obtain ⟨w, hw, p, c, dw⟩ := dual_dir deep hv hd
  refine fiber_trick sym dw hF hs ht cover hd
    (n := (v ⬝ᵥ w).toNat) (by omega) (by omega) ?_
  rw [Int.toNat_of_nonneg p.le]
  exact deep w hw

end OAI.NumberTheory.RankCircuits.Spectral.Exterior

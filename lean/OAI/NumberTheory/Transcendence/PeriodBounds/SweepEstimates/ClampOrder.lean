module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Clamping
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.Speed
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Address

/-!
# Order of inputs in clamping; quantitative pins

*Arithmetic estimates* §G5, backing: to interpret "compare x with the stop" either way.
This is already implicit in §E
(changing sign on the quotient doesn't matter thanks to Maxwell;
linear-coordinate API in §E).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

open Matrix

variable [StateLaws]
variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold]
variable {t : Therm} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem permute_comparison (x y : StateSpace A t ι) :
    y.lowOut x = (x.lowOut y).act (-1) ∧ y.highOut x = x.highOut y := by
  let S := ((1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).submatrix (Equiv.sumComm ι ι).symm id)
  let D := fromBlocks (1 : Matrix ι ι ℝ) (-1) 0 (1 : Matrix ι ι ℝ)
  let H := fromBlocks (-1 : Matrix ι ι ℝ) 0 1 (1 : Matrix ι ι ℝ)
  have hd : D.det ≠ 0 := by simp [D]
  have hh : H.det ≠ 0 := by simp [H, det_neg]
  have eq : D * S = H * D := by
    rw [show S = fromBlocks 0 1 1 0 by
      ext (i|i) (j|j) <;> simp [S, one_apply]]
    simp [D, H, fromBlocks_multiply]
  have hs : S.det ≠ 0 := by
    have : (D * S).det ≠ 0 := eq.symm ▸ by rw [det_mul]; exact mul_ne_zero hh hd
    rw [det_mul] at this
    exact right_ne_zero_of_mul this
  have h :
      (y.tensor x).act D =
        ((x.tensor y).act D).act (fromBlocks (-1) 0 1 1) := by
    rw [← StateSpace.act_mul hh hd, ← eq, StateSpace.act_mul hd hs, StateSpace.act_perm, StateSpace.tensor_comm]
  have sectionEq (a b : StateSpace A t ι) :
      ((a.tensor b).act D).gradeQ = a.lowOut b ∧
        ((a.tensor b).act D).gradeK = a.highOut b := by
    simpa only [sub_zero] using StateSpace.section_out a b 0
  have hn : (-1 : Matrix ι ι ℝ).det ≠ 0 := by simp [det_neg]
  rw [← (sectionEq y x).1, ← (sectionEq y x).2, h,
    StateSpace.gradeQ_act hn (by simp), StateSpace.gradeK_act hn (by simp),
    StateSpace.act_one, (sectionEq x y).1, (sectionEq x y).2]
  exact ⟨rfl, rfl⟩

theorem comparison_of_nodes_commutes (x y : ComplexState A t ι) (hx : x.Maxwell) (hy : y.Maxwell) :
    y.lowOut x = x.lowOut y ∧ y.highOut x = x.highOut y := by
  have h : (x.lowOut y).RMaxwell := StateSpace.Maxwell_real (hx.lowOut hy)
  rw [← h.neg]
  exact permute_comparison x y

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

open Vec

/-- Precision for Gate: clamp at actual self-defect cost.
Also relative dilation, shear bound between stops.
*Arithmetic estimates* §G5, L13559–60 and L13551–53. -/
class TollClaim : Prop where
  cost [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {k : ℝ} (hk : 1 ≤ k) (C : ℝ)
      {s : ℝ} (hs : 0 ≤ s) :
    let lo := stop A k C
    let hi := stop A k (mirror C)
    lo.Ds s lo ≤ 1 ∧
      ∀ x y : Pod A,
        (clamp k C x).Ds s (clamp k C y) ≤ x.Ds s y + lo.Ds s lo + hi.Ds s hi
  relative [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {k : ℝ} (hk : 1 ≤ k) (C D : ℝ) :
    (stop A k C).dial ((D - C) * k) = stop A k D ∧
    ShearBound (stop A k C) (stop A k D) (Real.exp ((C - D + 64) * k))

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

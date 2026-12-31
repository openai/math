module

public import OAI.NumberTheory.Langlands.UnipMeasure
public import OAI.NumberTheory.Langlands.LocalFieldBasic
import OAI.NumberTheory.Langlands.MatrixGroupScale
import OAI.NumberTheory.Langlands.LocalScale

/-!
# Additive measure on the Hessenberg matrices

With first subdiagonal 1, zeros strictly below that. Coordinates by
`arm r * u` (row r, upper unipotent u), or additively by row and
remaining free entries.
-/

public noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp.Hess

open NumberTheory.Langlands

open _root_.MeasureTheory MeasureTheory.Measure MGL
open scoped Matrix

variable {K : Type} [NontriviallyNormedField K] {n d : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) K

/-- Companion-like matrix (1 on first subdiagonal; arbitrary first row). -/
def arm (r : Fin n → K) : Mat :=
  Matrix.of fun i j =>
    if i.val = 0 then r j else if i.val = j.val + 1 then 1 else 0

lemma arm_apply (r : Fin n → K) (i j) :
    arm r i j = if i.val = 0 then r j else if i.val = j.val + 1 then 1 else 0 := by
  simp only [arm, Matrix.of_apply]

lemma continuous_arm : Continuous (arm (K := K) (n := n)) := by
  apply continuous_matrix
  intro i j
  simp only [arm_apply]
  split
  · exact continuous_apply _
  · exact continuous_const

lemma arm_corner [NeZero n] (r : Fin n → K) (u : unip n K) :
    (arm r * u.val.val) 0 0 = r 0 := by
  rw [Matrix.mul_apply]
  simp_rw [mem_unip.mp u.prop (Fin.zero_le _)]
  simp [arm_apply, Matrix.one_apply]

section Sn
private lemma arm_mul_zero (r : Fin (d+1) → K) (u : unip (d+1) K) (j) :
    (arm r * u.val.val) 0 j = (r ᵥ* u.val.val) j := by
  simp [Matrix.mul_apply, arm_apply, Matrix.vecMul, dotProduct]

private lemma arm_mul_succ (r : Fin (d+1) → K) (u : unip (d+1) K)
    (i : Fin d) (j) :
    (arm r * u.val.val) i.succ j = u.val.val i.castSucc j := by
  have he (k) : arm r i.succ k = if i.castSucc = k then 1 else 0 := by
    simp [arm_apply, Fin.ext_iff]
  simp [Matrix.mul_apply, he]

end Sn

lemma trace_arm_mul [NeZero n] (r : Fin n → K) (u : unip n K) :
    (arm r * u.val.val).trace = r 0 + simpleSum u.val := by
  cases n with
  | zero => exact (NeZero.ne (0:ℕ) rfl).elim
  | succ d =>
    rw [Matrix.trace, Fin.sum_univ_succ, simpleSum_succ]
    simp only [Matrix.diag_apply, arm_corner, arm_mul_succ]


/-- Iterated integral over the Hessenberg matrices is invariant by
translation by an upper triangular matrix. -/
lemma integral_translate [NeZero n] [LocalFld K] [IsUltrametricDist K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure (Fin n → K)) [μ.IsAddHaarMeasure]
    (dx : Measure K) [dx.IsAddHaarMeasure] (F : Mat → ℂ) (Δ : Mat)
    (hΔ : ∀ i j, j < i → Δ i j = 0) :
    ∫ u, (∫ r, F (arm r * u.val.val + Δ) ∂μ) ∂(unipHaar n dx)
      = ∫ u, (∫ r, F (arm r * u.val.val) ∂μ) ∂(unipHaar n dx) := by
  cases n with
  | zero => exact (NeZero.ne (0:ℕ) rfl).elim
  | succ d =>
    let s := Blocks.ones (d+1)
    let Y (r : Fin (d+1) → K) (x : s.Upper → K) :=
      Matrix.of (Fin.cases r (fun i => s.unipotentMatrix x i.castSucc))
    have coord (r) (x) :
        let u := (s.unipotentEquiv.symm x).val
        arm r * u.val = Y (r ᵥ* u.val) x := by
      ext i j
      induction i using Fin.cases with
      | zero => exact arm_mul_zero r _ j
      | succ i => exact arm_mul_succ r _ i j
    let δ (p : s.Upper) := Δ ⟨p.val.1.val+1, by have := s.upper_lt p; omega⟩ p.val.2
    have shift (r x) : Y r x + Δ = Y (r + Δ 0) (x + δ) := by
      ext i j
      induction i using Fin.cases with
      | zero => simp [Y]
      | succ i =>
        simp only [Matrix.add_apply, Y, Matrix.of_apply, Fin.cases_succ,
          s.unipotentMatrix_apply]
        split
        · rfl
        · next h =>
            have : ¬ i.castSucc < j := by simpa [s] using h
            rw [hΔ i.succ j (show j.val < i.castSucc.val + 1 by omega), add_zero]
    let ν := Measure.pi (fun _ : s.Upper => dx)
    have changeInt (G : Matrix (Fin (d+1)) (Fin (d+1)) K → ℂ) :
        ∫ u, (∫ r, G (arm r * u.val.val) ∂μ) ∂(unipHaar _ dx) =
        ∫ x, (∫ r, G (Y r x) ∂μ) ∂ν := by
      rw [← (s.measurePreserving_unipotentEquiv_symm dx).integral_comp
        s.unipotentHomeomorph.symm.measurableEmbedding]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      let g := s.unipotentEquiv.symm x
      have hm : detNorm g.val = 1 := by
        unfold detNorm; simp [det_of_mem_unip g.prop]
      simp_rw [coord]
      simpa only [hm, inv_one, one_smul] using
        (jacobian_vecMul μ g.val).integral (fun r => G (Y r x))
    rw [changeInt (fun z => F (z + Δ)), changeInt]
    simp_rw [shift]
    have hr x := (measurePreserving_add_right μ (Δ 0)).integral_comp
      (Homeomorph.addRight (Δ 0)).measurableEmbedding (fun r => F (Y r x))
    simp_rw [hr]
    exact (measurePreserving_add_right ν δ).integral_comp
      (Homeomorph.addRight δ).measurableEmbedding (fun x => ∫ r, F (Y r x) ∂μ)

end OAI.RepresentationTheory.Langlands.SCusp.Hess

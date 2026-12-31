module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Row
import OAI.NumberTheory.Langlands.Matrix.Frobenius

/-!
# Kernel coefficient operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Filter Topology
open scoped Analysis.Langlands.Frobenius

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable (X : UDual G)
variable {Z : Type} [TopologicalSpace Z]

omit [IsTopologicalGroup G] [CompactSpace G] in
lemma norm_ρ (g : G) : ‖X.ρ g‖ = ‖(1 : X.Mat)‖ := by
  have h : ‖(1 : X.Mat) * X.ρ g‖ = ‖(1 : X.Mat)‖ :=
    Matrix.frobenius_norm_mul_unitary (1 : X.Mat) (X.urep.unitary g)
  rwa [one_mul] at h

omit [IsTopologicalGroup G] [CompactSpace G] in
lemma continuous_ρ : Continuous X.ρ := X.urep.continuous_ρ

omit [IsTopologicalGroup G] [CompactSpace G] in
lemma continuous_matrix : Continuous (matrix X) := Mean.continuous_cen _

omit [IsTopologicalGroup G] [CompactSpace G] in
lemma norm_matrix_le (m : Mean G) : ‖matrix X m‖ ≤ ‖(1 : X.Mat)‖ := by
  refine (m.norm_cen_le (continuous_ρ X)).trans ?_
  simp only [norm_ρ, Mean.expect_const, le_refl]

lemma row_smul (c : ℝ) (f : G → ℝ) :
    row X (fun x => c * f x) = c • row X f := by
  simp only [row, mul_smul, Mean.cen_smul]

lemma row_add (f g : G → ℝ) :
    row X (fun x => f x + g x) = row X f + row X g := by
  simp only [row, add_smul, Mean.cen_add]

lemma row_left {f : G → ℝ} (cf : Continuous f) (a : G) :
    row X (fun x => f (a*x)) = X.ρ a⁻¹ * row X f := by
  rw [row, row, ← haar_cen_left a⁻¹, ← Mean.cen_const_mul]
  · exact Mean.cen_congr _ (fun x => by rw [mul_inv_cancel_left, map_mul, mul_smul_comm])
  · exact (cf.comp (continuous_const.mul continuous_id)).smul (continuous_ρ X)

lemma continuous_row {f : Z → G → ℝ} (cf : Continuous (Function.uncurry f)) :
    Continuous (fun z => row X (f z)) := by
  apply Mean.continuous_cen_right
  exact cf.smul ((continuous_ρ X).comp continuous_snd)

lemma row_expect [T2Space G] [CompactSpace Z] [T2Space Z] (m : Mean Z)
    {f : Z → G → ℝ} (cf : Continuous (Function.uncurry f)) :
    row X (fun x => m.expect fun z => f z x) = m.cen fun z => row X (f z) := by
  unfold row
  rw [m.cen_swap]
  · exact Mean.cen_congr _ (fun _ => (m.cen_smul_const ..).symm)
  · exact cf.smul ((continuous_ρ X).comp continuous_snd)

section Extract

variable (M : X.Mat)

lemma extract_smul (c : ℝ) (k : G → G → ℝ) :
    extract X M (fun x y => c * k x y) = c • extract X M k := by
  simp only [extract, mul_smul, Mean.cen_smul]

lemma extract_add (k k' : G → G → ℝ) :
    extract X M (fun x y => k x y + k' x y) = extract X M k + extract X M k' := by
  simp only [extract, add_smul, Mean.cen_add]

omit [CompactSpace G] in
lemma extraction_kernel :
    Continuous (fun p : G × G => X.ρ p.1 * M * X.ρ p.2⁻¹) :=
  (((continuous_ρ X).comp continuous_fst).mul continuous_const).mul
    ((continuous_ρ X).comp continuous_snd.inv)

lemma extract_expect [T2Space G] [CompactSpace Z] [T2Space Z] (m : Mean Z)
    {f : Z → G → G → ℝ} (cf : Continuous (fun p : Z × G × G => f p.1 p.2.1 p.2.2)) :
    extract X M (fun x y => m.expect fun z => f z x y) =
      m.cen fun z => extract X M (f z) := by
  unfold extract
  rw [m.cen_swap]
  · exact Mean.cen_congr _ (fun _ => (m.cen_smul_const ..).symm)
  · exact cf.smul ((extraction_kernel X M).comp continuous_snd)

lemma extract_eq {k : G → G → ℝ} (ck : Continuous (Function.uncurry k)) :
    extract X M k =
      (Haar G).cen fun y => row X (fun x => k x y) * M * X.ρ y⁻¹ := by
  have c := ck.smul (extraction_kernel X M)
  rw [extract, haarPair, Mean.cen_map, Mean.cen_prod]
  · apply Mean.cen_congr
    intro y
    rw [row, ← Mean.cen_mul_const, ← Mean.cen_mul_const]
    apply Mean.cen_congr
    intro x
    simp only [Prod.fst_swap, Prod.snd_swap, smul_mul_assoc]
  · exact c.comp continuous_swap
  · exact c

end Extract

section
variable [RowPW G]

lemma tr_one : tr X 1 = 1 := by
  simp [tr, (RowPW.pos X).ne']

lemma tr_ext {A B : X.Mat} (h : ∀ M, tr X (A*M) = tr X (B*M)) : A = B := by
  ext i j
  simpa [tr, Matrix.trace, Matrix.mul_apply, Matrix.single, ite_and, (RowPW.pos X).ne'] using h (Matrix.single j i 1)

lemma tr_smul_one (c : ℂ) : tr X (c • 1) = c := by
  rw [map_smul, tr_one, smul_eq_mul, mul_one]

lemma scalar_inj {a b : ℂ} (e : a • (1:X.Mat) = b • 1) : a = b := by
  simpa only [tr_smul_one] using congrArg (tr X) e

lemma mat_one_ne : (1 : X.Mat) ≠ 0 := by
  intro e
  have h := tr_one X
  rw [e, map_zero] at h
  exact zero_ne_one h

lemma norm_le_one_of_matrix {m : Mean G} {c : ℂ} (h : matrix X m = c • 1) :
    ‖c‖ ≤ 1 := by
  have e := norm_matrix_le X m
  rw [h, norm_smul] at e
  exact le_of_mul_le_mul_right (by simpa) (norm_pos_iff.mpr (mat_one_ne X))

lemma schur_avg (A : X.Mat) :
    (Haar G).cen (fun g => X.ρ g * A * X.ρ g⁻¹) = tr X A • 1 := by
  let F g := X.ρ g * A * X.ρ g⁻¹
  have comm (h : G) : (Haar G).cen F * X.ρ h = X.ρ h * (Haar G).cen F := by
    have cf : Continuous F := ((continuous_ρ X).mul continuous_const).mul
      ((continuous_ρ X).comp continuous_inv)
    rw [← Mean.cen_mul_const, ← Mean.cen_const_mul, ← haar_cen_left h]
    · exact Mean.cen_congr _ (fun g => by
        dsimp only [F]
        rw [mul_assoc, ← map_mul, mul_inv_rev, inv_mul_cancel_right, map_mul]
        simp only [mul_assoc])
    · exact cf.mul continuous_const
  obtain ⟨c,hc⟩ := RowPW.schur X _ comm
  have trace (g) : tr X (F g) = tr X A := by
    simp only [tr, F, LinearMap.smul_apply, Matrix.traceLinearMap_apply]
    rw [Matrix.trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have e : (Haar G).cen (fun g => tr X (F g)) = tr X ((Haar G).cen F) :=
    Mean.cen_lin _ ((tr X).restrictScalars ℝ) F
  simp only [hc,tr_smul_one,trace, Mean.cen_const] at e
  rw [e]
  exact hc

lemma extract_relative (M : X.Mat) {f : G → ℝ} (cf : Continuous f) (g : G) :
    extract X M (fun x y => f ((g*y)⁻¹*x)) =
      tr X (row X f * M) • X.ρ g := by
  rw [extract_eq]
  · simp only [row_left X cf, inv_inv, map_mul]
    calc
      _ = X.ρ g * (Haar G).cen
          (fun y => X.ρ y * (row X f * M) * X.ρ y⁻¹) := by
        rw [← Mean.cen_const_mul]
        simp only [mul_assoc]
      _ = _ := by rw [schur_avg, mul_smul_comm, mul_one]
  · exact cf.comp (((continuous_const.mul continuous_snd).inv).mul continuous_fst)

end

open scoped _root_.Matrix

lemma Mean.cen_star {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [StarAddMonoid V] [StarModule ℝ V] (m : Mean Z) (f : Z → V) :
    m.cen (fun z => star (f z)) = star (m.cen f) :=
  m.cen_lin (⟨⟨star, star_add⟩, fun c x => by simp⟩ : V →ₗ[ℝ] V) f

omit [IsTopologicalGroup G] [CompactSpace G] in
lemma ρ_inv (g : G) : X.ρ g⁻¹ = star (X.ρ g) := X.urep.ρ_inv g

omit [IsTopologicalGroup G] [CompactSpace G] in
lemma matrix_inv (m : Mean G) :
    m.cen (fun g => X.ρ g⁻¹) = star (matrix X m) := by
  simp only [ρ_inv, Mean.cen_star, matrix]

omit [IsTopologicalGroup G] [CompactSpace G] in
open scoped _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius in
private lemma var_alg (m : Mean Z) (f : Z → X.Mat) (r : ℝ) (h : ∀ z, ‖f z‖ = r) :
    m.expect (fun z => ‖f z - m.cen f‖ ^ 2) = r^2 - ‖m.cen f‖ ^ 2 := by
  have l := m.dual_cen ((innerₗ X.Mat).flip (m.cen f)) f
  change inner ℝ (m.cen f) (m.cen f) = m.expect (fun z => inner ℝ (f z) (m.cen f)) at l
  simp only [norm_sub_sq_real, h, Mean.expect_add, Mean.expect_sub, Mean.expect_const,
    Mean.expect_const_mul, ← l, real_inner_self_eq_norm_sq]
  ring

omit [IsTopologicalGroup G] [CompactSpace G] in
lemma ρ_variance (m : Mean G) :
    m.expect (fun g => ‖X.ρ g - matrix X m‖ ^ 2) = ‖(1 : X.Mat)‖^2 - ‖matrix X m‖ ^ 2 :=
  var_alg X m _ _ (norm_ρ X)

omit [IsTopologicalGroup G] [CompactSpace G] in
lemma matrix_pure {m : Mean G} {c : ℂ} (h : matrix X m = c • 1)
    (hc : ‖c‖ = 1) (g : G) (hg : g ∈ m.support) : X.ρ g = c • 1 := by
  rw [← h, ← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
  exact hg (fun g => ‖X.ρ g - matrix X m‖ ^ 2)
    (((continuous_ρ X).sub continuous_const).norm.pow 2) (fun _ => sq_nonneg _)
    (by rw [ρ_variance, h, norm_smul, hc, one_mul, sub_self])

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Pair

/-!
# Trace duality
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix
open scoped Analysis.Langlands.Frobenius BlockNorm

variable (M : ModeAlg) {ι κ τ : Type}


set_option backward.isDefEq.respectTransparency.types false in
lemma normSq_eq (x) : M.normSq x = ‖x‖ ^ 2 / M.n := by
  change (x.valᴴ * x.val).trace.re / _ = ‖x.val‖ ^ 2 / M.n
  congr 1
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  simp [trace, mul_apply, Complex.sq_norm]
  exact Finset.sum_comm
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

lemma normSq_nonneg (x) : 0 ≤ M.normSq x := by
  rw [M.normSq_eq]; positivity

@[simp] lemma normSq_eq_zero {x} : M.normSq x = 0 ↔ x = 0 := by
  simp [M.normSq_eq, M.n_pos.ne']

@[simp] lemma normSq_zero : M.normSq 0 = 0 := by simp

lemma theta_sq_le_normSq (x) : M.theta x ^ 2 ≤ M.normSq x := by
  have h := M.normSq_nonneg (x - M.theta x • 1)
  simp [normSq, sub_mul, mul_sub] at h ⊢
  linarith

set_option backward.isDefEq.respectTransparency.types false in
lemma tr_adjoint_sq [Fintype ι] [Fintype κ] (F : M.Rect ι κ) :
    M.tr (Fᴴ * F) = ∑ i, ∑ j, M.normSq (F i j) := by
  simp [M.tr_eq_sum, mul_apply, normSq]
  exact Finset.sum_comm

lemma tr_adjoint_sq_nonneg [Fintype ι] [Fintype κ] (F : M.Rect ι κ) :
    0 ≤ M.tr (Fᴴ * F) := by
  rw [M.tr_adjoint_sq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => M.normSq_nonneg _

set_option backward.isDefEq.respectTransparency.types false in
@[simp] lemma tr_adjoint_sq_eq_zero [Fintype ι] [Fintype κ] (F : M.Rect ι κ) :
    M.tr (Fᴴ * F) = 0 ↔ F = 0 := by
  rw [M.tr_adjoint_sq,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => M.normSq_nonneg _)]
  simp_rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => M.normSq_nonneg _)]
  simp [Matrix.ext_iff]
  rfl

variable [Fintype ι]

set_option backward.isDefEq.respectTransparency.types false in
lemma tr_square (x : M.Probe ι) : M.tr (M.square x) = ∑ i, M.normSq (x i) := by
  rw [M.square_col, M.tr_mul_comm, M.tr_adjoint_sq]
  simp

@[simp] lemma tr_square_eq_zero (x : M.Probe ι) : M.tr (M.square x) = 0 ↔ x = 0 := by
  rw [M.tr_square, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => M.normSq_nonneg _)]
  simp [funext_iff]

@[simp] lemma square_eq_zero (x : M.Probe ι) : M.square x = 0 ↔ x = 0 :=
  ⟨fun h => (M.tr_square_eq_zero _).mp (by rw [h, map_zero]), fun h => by simp [h]⟩

lemma eval_self_nonneg {X : M.Sq ι} (h : X.IsHermitian) : 0 ≤ M.eval X X := by
  simpa only [eval_apply, h.eq] using M.tr_adjoint_sq_nonneg X

lemma eval_self_eq_zero {X : M.Sq ι} (h : X.IsHermitian) : M.eval X X = 0 ↔ X = 0 := by
  simpa only [eval_apply, h.eq] using M.tr_adjoint_sq_eq_zero X

lemma eval_injective : Function.Injective (M.eval (ι := ι)) := by
  intro X Y h
  apply sub_eq_zero.mp
  apply (M.tr_adjoint_sq_eq_zero _).mp
  rw [M.tr_mul_comm, ← M.eval_apply, M.sub_eval, h]
  simp

lemma eval_surjective : Function.Surjective (M.eval (ι := ι)) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := M.pairing) Subspace.dual_finrank_eq.symm).mp M.eval_injective

lemma herm_ext {X Y : M.Sq ι} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (h : ∀ Z : M.Sq ι, Z.IsHermitian → M.eval X Z = M.eval Y Z) : X = Y := by
  apply sub_eq_zero.mp
  apply (M.eval_self_eq_zero (hX.sub hY)).mp
  rw [M.sub_eval, LinearMap.sub_apply, h _ (hX.sub hY), sub_self]

def hermPairing : M.herm ι →ₗ[ℝ] Module.Dual ℝ (M.herm ι) where
  toFun X := (M.eval X.val).comp (M.herm ι).subtype
  map_add' X Y := by ext; simp [M.add_eval]
  map_smul' r X := by ext; simp [M.smul_eval]

@[simp] lemma hermPairing_apply (X Y : M.herm ι) : M.hermPairing X Y = M.eval X.val Y.val := rfl

lemma hermPairing_bijective : Function.Bijective (M.hermPairing (ι := ι)) := by
  have hinj : Function.Injective (M.hermPairing (ι := ι)) := by
    intro X Y h
    apply Subtype.ext
    apply M.herm_ext X.property Y.property
    intro Z hZ
    have t := DFunLike.congr_fun h (⟨Z,hZ⟩ : M.herm ι)
    simpa using t
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hinj⟩

lemma exists_eval (L : M.Sq ι →ₗ[ℝ] ℝ) : ∃ g : M.Sq ι, g.IsHermitian ∧
    ∀ X : M.Sq ι, X.IsHermitian → M.eval g X = L X := by
  obtain ⟨g,hg⟩ := M.hermPairing_bijective.surjective (L.comp (M.herm ι).subtype)
  refine ⟨g.val, g.property, ?_⟩
  intro X hX
  have t := DFunLike.congr_fun hg (⟨X,hX⟩ : M.herm ι)
  simpa using t

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

module

public import OAI.NumberTheory.Transcendence.Curves.Paths.TWordsTopology
public import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Sum norm on truncated words

On a finite alphabet, use the ℓ¹ norm so multiplication is contractive.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Series

variable {α R S : Type*} [Finite α] {n : ℕ} {l : List α}

section
variable [NormedAddCommGroup R]

/-- Implementation via PiLp; keep reductions light by not exposing it.
Use the instance below instead. -/
def normedGroupAux : ULift.{0} (NormedAddCommGroup (TWords R α n)) := by
  letI := (PiLp.normedAddCommGroupToPi 1 (fun _ : Word α n => R)).toNormedAddGroup
  exact ⟨NormedAddCommGroup.induced _ _ (coeffEquivₗ ℤ) coeff_injective⟩

instance normedGroup : NormedAddCommGroup (TWords R α n) where
  __ := normedGroupAux.down
  toAddCommGroup := inferInstance
  toUniformSpace := inferInstance
  uniformity_dist := by exact normedGroupAux.down.uniformity_dist
  dist_eq := by exact normedGroupAux.down.dist_eq

theorem norm_eq_sum (f : TWords R α n) :
    ‖f‖ = ∑ w : Word α n, ‖f w‖ := by
  change ‖WithLp.toLp 1 f.coeff‖ = _
  rw [PiLp.norm_eq_of_L1]
  simp

theorem norm_apply_le (f : TWords R α n) (l : List α) :
    ‖f l‖ ≤ ‖f‖ := by
  by_cases hl : l.length ≤ n
  · rw [norm_eq_sum]
    exact Finset.single_le_sum (f := fun w : Word α n => ‖f w‖)
      (by intros; exact norm_nonneg _) (Finset.mem_univ ⟨l, hl⟩)
  · rw [apply_of_length_gt _ (Nat.lt_of_not_ge hl), norm_zero]
    exact norm_nonneg _

theorem norm_le_card_mul {f : TWords R α n} {C : ℝ}
    (h : ∀ l : List α, l.length ≤ n → ‖f l‖ ≤ C) :
    ‖f‖ ≤ Fintype.card (Word α n) * C := by
  rw [norm_eq_sum]
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (f := fun w : Word α n => ‖f w‖) (g := fun _ => C) (fun w _ => h _ w.isLe)

instance [SeminormedRing S] [Module S R] [IsBoundedSMul S R] :
    IsBoundedSMul S (TWords R α n) := by
  refine IsBoundedSMul.of_norm_smul_le fun r f => ?_
  rw [norm_eq_sum, norm_eq_sum, Finset.mul_sum]
  simp only [smul_apply]
  exact Finset.sum_le_sum fun _ _ => norm_smul_le ..

instance [NormedField S] [NormedSpace S R] : NormedSpace S (TWords R α n) where
  norm_smul_le := norm_smul_le

end

section
variable [NormedRing R]

theorem norm_smul_W (r : R) (hl : l.length ≤ n) :
    ‖(r • W l : TWords R α n)‖ = ‖r‖ := by
  classical
  rw [norm_eq_sum, Finset.sum_eq_single (⟨l, hl⟩ : Word α n)]
  · simp [hl]
  · intro w _ hw
    have : l ≠ w.val := fun h => hw (BWord.ext h.symm)
    simp [this]
  · simp

theorem norm_smul_W_le (r : R) (l : List α) :
    ‖(r • W l : TWords R α n)‖ ≤ ‖r‖ := by
  by_cases h : l.length ≤ n
  · rw [norm_smul_W _ h]
  · simp [W_of_length_gt (Nat.lt_of_not_ge h)]

section
omit [Finite α]
private theorem left (r : R) (f : TWords R α n) : const r * f = r • f := by ext; simp

private theorem right (r : R) (l : List α) :
    (W l * const r : TWords R α n) = const r * W l := by
  classical
  ext; simp

private theorem smul_product (r s : R) (l q : List α) :
    ((r • W l) * (s • W q) : TWords R α n) = (r*s) • W (l++q) := by
  simp only [← left]
  rw [mul_assoc, ← mul_assoc (W l), right, mul_assoc (const s), W_mul_W, ← mul_assoc,
      const_mul]
end

instance : NormedRing (TWords R α n) where
  dist_eq := normedGroup.dist_eq
  norm_mul_le f g := by
    conv_lhs => rw [← sum_W f, ← sum_W g, Finset.sum_mul]
    conv_rhs => rw [norm_eq_sum, norm_eq_sum, Finset.sum_mul]
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun w _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [smul_product]
    exact (norm_smul_W_le _ _).trans (norm_mul_le ..)

instance [NormedField S] [NormedAlgebra S R] : NormedAlgebra S (TWords R α n) where
  norm_smul_le := norm_smul_le

@[simp] theorem norm_const (r : R) : ‖(const r : TWords R α n)‖ = ‖r‖ := by
  simpa [← left] using norm_smul_W (α := α) (n := n) r (l := []) (by simp)

instance [NormOneClass R] : NormOneClass (TWords R α n) where
  norm_one := (norm_const _).trans norm_one

@[simp] theorem norm_W [NormOneClass R] (l : List α) :
    ‖(W l : TWords R α n)‖ = if l.length ≤ n then 1 else 0 := by
  split
  · rename_i h; simpa using norm_smul_W (1 : R) h
  · rename_i h; simp [W_of_length_gt (Nat.lt_of_not_ge h)]

@[simp] theorem norm_X [NormOneClass R] (a : α) :
    ‖(X a : TWords R α n)‖ = if 1 ≤ n then 1 else 0 := norm_W _

theorem norm_X_le [NormOneClass R] (a : α) :
    ‖(X a : TWords R α n)‖ ≤ 1 := by rw [norm_X]; split <;> simp

end

theorem norm_trunc_le [NormedCommRing R] {m : ℕ} (h : Bound.fin m ≤ .fin n)
    (f : TWords R α n) : ‖trunc h f‖ ≤ ‖f‖ := by
  rw [norm_eq_sum f]
  conv_lhs => rw [← sum_W f, map_sum]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun _ _ => ?_)
  rw [map_smul, trunc_W]
  exact norm_smul_W_le ..

end OAI.NumberTheory.Transcendence.Curves.Series

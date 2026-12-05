module

public import OAI.Yamabe.AntiSelfDual.Symbol
public import OAI.Yamabe.Manifolds.Gram.Forms

namespace OAI

/-! # Fiber metrics compatible with the anti-self-dual symbol -/

set_option autoImplicit false
public noncomputable section
open scoped RealInnerProductSpace

namespace Yamabe.AntiSelfDual
open Monopole Manifolds

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Hilbert-Schmidt fiber metric on `Source W`. -/
def sourceGram (g : Gram W) : Gram (Source W) :=
  ∑ i, Gram.pull (div (E4.basis i)) g

/-- Coordinate-sum metric on self-dual components. -/
def selfDualGram (g : Gram W) : Gram (DualityComponents W) :=
  ∑ i, Gram.pull (DualityComponents.proj i) g

/-- Fiber metric on `Target W`. -/
def targetGram (g : Gram W) : Gram (Target W) :=
  (selfDualGram g).cross g

variable (g : Gram W)

private theorem pull_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] W) (x y : E) : g.pull A x y = g (A x) (A y) := rfl

theorem sourceGram_apply (a a' : Source W) :
    sourceGram g a a' = ∑ i, g (a (E4.basis i)) (a' (E4.basis i)) := by
  simp only [sourceGram, sum_apply, pull_apply, div_apply]

theorem selfDualGram_apply (s s' : DualityComponents W) :
    selfDualGram g s s' = ∑ i, g (s i) (s' i) := by
  simp only [selfDualGram, sum_apply, pull_apply, DualityComponents.proj_apply]

theorem targetGram_apply (b b' : Target W) :
    targetGram g b b' = selfDualGram g b.1 b'.1 + g b.2 b'.2 := by
  simp only [targetGram, Gram.cross, add_apply, pull_apply]
  rfl

@[simp] theorem sourceGram_flat_left (ξ : E4) (w : W) (a : Source W) :
    sourceGram g (flat ξ w) a = g w (a ξ) := by
  simp only [sourceGram_apply, flat_apply, map_smul, smul_apply, E4.basis, Rn.inner_basis]
  simp only [← (g w).map_smul, ← a.map_smul, ← map_sum, Rn.sum_smul_basis]

@[simp] theorem sourceGram_flat_right (a : Source W) (ξ : E4) (w : W) :
    sourceGram g a (flat ξ w) = g (a ξ) w := by
  simp only [sourceGram_apply, flat_apply, map_smul, E4.basis, Rn.inner_basis]
  simp only [← smul_apply, ← g.map_smul, ← a.map_smul,
    ← sum_apply, ← map_sum, Rn.sum_smul_basis]

theorem skew_grad (ξ : E4) (w : W) (a : Source W) :
    sourceGram g (grad ξ w) a = -g w (div ξ a) := by
  simp [grad_eq]

theorem skew_symbol (ξ : E4) (a : Source W) (b : Target W) :
    targetGram g (symbol ξ a) b = -sourceGram g a (dual ξ b) := by
  simp only [targetGram_apply, selfDualGram_apply, symbol_fst, symbol_snd, dual_eq,
    map_neg, map_add, map_sum, sourceGram_flat_right, neg_neg]
  exact add_comm ..

theorem conformal_symbol (ξ : E4) (a a' : Source W) :
    targetGram g (symbol ξ a) (symbol ξ a') = ‖ξ‖ ^ 2 * sourceGram g a a' := by
  rw [skew_symbol, dual_symbol, map_neg, neg_neg, map_smul, smul_eq_mul]

variable {g}

theorem isGram_sourceGram (hg : IsGram g) : IsGram (sourceGram g) where
  symm a a' := by
    rw [sourceGram_apply, sourceGram_apply]
    exact Finset.sum_congr rfl fun _ _ => hg.symm _ _
  pos {a} ha := by
    rw [sourceGram_apply]
    apply Finset.sum_pos'
    · intro i _
      obtain h | h := eq_or_ne (a (E4.basis i)) 0
      · simp only [h, map_zero, le_refl]
      exact (hg.pos h).le
    · obtain ⟨i, hi⟩ : ∃ i, a (E4.basis i) ≠ 0 := by
        by_contra! h
        apply ha
        rw [← sum_flat a]
        simp only [h, map_zero, Finset.sum_const_zero]
      exact ⟨i, Finset.mem_univ i, hg.pos hi⟩

theorem isGram_targetGram (hg : IsGram g) : IsGram (targetGram g) := by
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : E4)
  have hs := isGram_sourceGram hg
  constructor
  · intro b b'
    obtain ⟨a, rfl⟩ := symbol_surjective hξ b
    obtain ⟨a', rfl⟩ := symbol_surjective hξ b'
    rw [conformal_symbol, conformal_symbol, hs.symm]
  · intro b hb
    obtain ⟨a, rfl⟩ := symbol_surjective hξ b
    have ha : a ≠ 0 := by rintro rfl; exact hb (map_zero _)
    rw [conformal_symbol]
    exact mul_pos (by positivity) (hs.pos ha)

end Yamabe.AntiSelfDual

end

end OAI

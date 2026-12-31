module

public import OAI.NumberTheory.Langlands.MGL.MatrixGroupBasic
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Positive characters determined by scalars

For GL over a topological field, two continuous positive characters agreeing on
scalars coincide (even without continuity). The continuity version is exactly
what we want over adèles too. This reduces Haar-modulus calculations to scalars.
-/

public section

open Matrix
open scoped NNReal

namespace OAI.NumberTheory.Langlands.MGL

/-- Continuous positive characters on GL are determined on scalar matrices. -/
class CharactersDetermined (R : Type) [CommRing R] [TopologicalSpace R] : Prop where
  eq_of_scalar {n : ℕ} (f g : MGL n R →* ℝ≥0) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, f (scalar (Fin n) x) = g (scalar (Fin n) x)) : ∀ a, f a = g a

variable {n : ℕ} {K : Type} [Field K]

@[elab_as_elim]
lemma diag_root_induction {P : MGL n K → Prop} (g : MGL n K)
    (hdiag : ∀ a, P (diag a))
    (hroot : ∀ (i j : Fin n) (h : i ≠ j) (x : K), P (root h x))
    (hmul : ∀ a b, P a → P b → P (a * b)) : P g := by
  let Q (A : Matrix (Fin n) (Fin n) K) := ∃ a : MGL n K, a.val = A ∧ P a
  suffices Q g.val by
    obtain ⟨a, e, ha⟩ := this
    rwa [← Units.ext e]
  apply diagonal_transvection_induction_of_det_ne_zero Q _ (GeneralLinearGroup.det_ne_zero g)
  · intro a ha
    rw [det_diagonal, Finset.prod_ne_zero_iff] at ha
    exact ⟨diag (fun i ↦ Units.mk0 _ (ha i (Finset.mem_univ i))), rfl, hdiag _⟩
  · rintro ⟨i, j, h, x⟩; exact ⟨root h x, rfl, hroot _ _ _ _⟩
  · rintro _ _ - - ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    exact ⟨_, rfl, hmul a b ha hb⟩

private lemma char_conj (f : MGL n K →* ℝ≥0) {u a b : MGL n K} (e : u * a = b * u) :
    f a = f b := by
  apply mul_left_cancel₀ ((Group.isUnit u).map f).ne_zero
  rw [← map_mul, e, map_mul, mul_comm]

lemma character_root (f : MGL n K →* ℝ≥0) {i j : Fin n} (h : i ≠ j) (x : K) :
    f (root h x) = 1 := by

  let d : Fin n → Kˣ := fun k ↦ if k = i then -1 else 1
  have e : diag d * root h x = root h (-x) * diag d := by
    apply Units.ext
    simp only [Units.val_mul, val_diag, val_root, Matrix.transvection,
      mul_add, add_mul, mul_one, one_mul, add_right_inj]
    ext k l
    rw [diagonal_mul, mul_diagonal, Matrix.single_apply, Matrix.single_apply]
    split
    · next hh => rcases hh with ⟨rfl, rfl⟩; simp [d, h.symm]
    · simp
  apply (pow_left_inj₀ bot_le bot_le (by decide : 2 ≠ 0)).mp
  calc
    _ = f (root h x) * f (root h (-x)) := by rw [← char_conj f e, pow_two]
    _ = _ := by rw [← map_mul, root_neg, mul_inv_cancel, map_one, one_pow]

lemma character_diag_pow [NeZero n] (f : MGL n K →* ℝ≥0) (a : Fin n → Kˣ) :
    (f (diag a)) ^ n = f (scalar (Fin n) (∏ i, a i)) := by
  let F := f.comp diag
  have key (w : Equiv.Perm (Fin n)) : F (a ∘ w) = F a := by
    have e : weyl K w * diag (a ∘ w) = diag a * weyl K w := by
      apply Units.ext; ext i j
      by_cases h : i = w j <;> simp [weyl_apply, h]
    exact char_conj f e

  have sc (x : Kˣ) : scalar (Fin n) x = diag (fun _ ↦ x) := Units.ext rfl
  have e : ∏ i : Fin n, (a ∘ Equiv.addRight i) = fun _ ↦ ∏ j, a j := by
    funext k
    rw [Finset.prod_apply]
    exact Equiv.prod_comp (Equiv.addLeft k) a
  rw [sc, ← e]
  change F a ^ n = F _
  simp_rw [map_prod, key]; simp

lemma characters_eq_of_scalar (f g : MGL n K →* ℝ≥0)
    (h : ∀ x, f (scalar (Fin n) x) = g (scalar (Fin n) x)) (a : MGL n K) :
    f a = g a := by
  rcases eq_or_ne n 0 with rfl | hn
  · have : a = 1 := Units.ext (Matrix.ext fun i ↦ i.elim0)
    simp [this]
  have : NeZero n := ⟨hn⟩
  induction a using diag_root_induction with
  | hdiag =>
    apply (pow_left_inj₀ bot_le bot_le hn).mp
    rw [character_diag_pow, character_diag_pow, h]
  | hroot => rw [character_root, character_root]
  | hmul a b ha hb => rw [map_mul, map_mul, ha, hb]

instance [TopologicalSpace K] : CharactersDetermined K where
  eq_of_scalar f g _ _ := characters_eq_of_scalar f g

end OAI.NumberTheory.Langlands.MGL

module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OKMod
public import OAI.NumberTheory.Langlands.GField
import OAI.NumberTheory.Langlands.WeightMonodromy.Cover.Cube

/-!
# A uniform cube lemma for number fields

Fourier covering argument of P7, using the ring of integers,
finite products of segments and a product-separation bound. See the files
in `Cover/`. Main application: uniform boxes for the literal lift.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open NumberField ArithmeticIntersections

theorem exists_cube_constant :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : GField) (x : K),
      ∃ y : 𝓞 K, ∀ σ : K →+* ℂ, ‖σ (x - y)‖ ≤ C * rootDiscr K :=
  ⟨6 * Cover.B, by linarith [Cover.four_le_B], fun _ x => Cover.cube x⟩

theorem exists_okmod_cover :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : GField) (n : ℕ+) (x : OKMod K n),
      ∃ y : 𝓞 K, OKMod.mk K n y = x ∧
        ∀ σ : K →+* ℂ, ‖σ y‖ ≤ (n : ℕ) * (C * rootDiscr K) := by
  obtain ⟨C, hc, h⟩ := exists_cube_constant
  refine ⟨C, hc, fun K n x => ?_⟩
  obtain ⟨z, rfl⟩ := OKMod.surjective_mk K n x
  obtain ⟨y, hy⟩ := h K ((z : K) / (n : ℕ))
  refine ⟨z - (n : ℕ) * y, by simp, fun σ => ?_⟩
  have hn : ((n : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr n.pos.ne'
  have e : ((z - (n : ℕ) * y : 𝓞 K) : K) = (n : ℕ) * ((z : K) / (n : ℕ) - y) := by
    rw [mul_sub, mul_div_cancel₀ _ hn]
    simp
  rw [e, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hy σ) (Nat.cast_nonneg _)

end OAI.NumberTheory.Langlands.WeightMonodromy

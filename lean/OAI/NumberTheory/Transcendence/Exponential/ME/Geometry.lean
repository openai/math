module

public import OAI.NumberTheory.Transcendence.Exponential.ME.Conjugate
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.J
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Upper

/-! # Geometry of the j-map and high Hecke neighbors

We use:
* Every conjugate AB-pair can be realized (by surjectivity of j).
* If im(z)>1, the "high" Hecke neighbor nz has unique j-value among
  Hecke representatives of determinant up to n.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

local notation "ω" => 2 * π * I

open OAI.NumberTheory.Transcendence.MixedTate Elliptic

namespace Point

lemma realized (a b : ℂ) (h : (a^3 - b^2) / 1728 ≠ 0) : ∃ P : Point, a = P.A ∧ b = P.B := by
  obtain ⟨τ, he⟩ := surj_j (invariant (a/12) (-b/216))
  rw [j_pairJ, pairJ] at he
  have hn : Elliptic.disc (a/12) (-b/216) ≠ 0 := by
    convert! h using 1
    unfold Elliptic.disc
    ring
  obtain ⟨t, -, ha, hb⟩ := scale_of_invariant (Elliptic.disc_ne _) hn he
  rw [std_g₂] at ha
  rw [std_g₃] at hb
  refine ⟨⟨τ, tatePeriod/t⟩, ?_, ?_⟩
  · dsimp only [A]
    linear_combination 12 * ha
  · dsimp only [B]
    linear_combination -216 * hb

variable {P : Point} {n : ℕ}

lemma conjugate (hs : P.s ≠ 0) (σ : ℂ ≃ₐ[ℚ] ℂ) : ∃ Q, Matches σ P Q := by
  have hd : σ P.disc ≠ 0 := (map_ne_zero σ).mpr (disc_ne hs)
  rw [disc_eq, map_div₀, map_sub, map_pow, map_pow, map_ofNat] at hd
  obtain ⟨Q, ha, hb⟩ := realized _ _ hd
  exact ⟨_, ha, hb⟩

lemma step_ne (hs : P.s ≠ 0) (g : Hecke n) : (P.step g).s ≠ 0 := by
  rw [step_s]
  exact mul_ne_zero (by exact_mod_cast g.a_pos.ne') hs

def tupleJ (X : Tuple) : ℂ := (X 0)^3 / (((X 0)^3 - (X 1)^2) / 1728)

lemma map_tupleJ (σ : ℂ ≃ₐ[ℚ] ℂ) (X : Tuple) :
    σ (tupleJ X) = tupleJ (σ ∘ X) := by
  simp [tupleJ, map_ofNat]

lemma j_eq (hs : P.s ≠ 0) : j P.z = P.A ^ 3 / P.disc := by
  rw [j, disc, A, mul_pow, ← pow_mul, show 4 * 3 = 12 from rfl,
    mul_div_mul_left _ _ (pow_ne_zero _ hs)]

lemma step_j (hs : P.s ≠ 0) (g : Hecke n) :
    j (P.step g).z = tupleJ (P.tup g) := by
  rw [j_eq (step_ne hs g), disc_eq, tupleJ, tup_zero, tup_one]

end Point

-- As in ModularGroup.exists_bound_of_invariant_of_isBigO.
lemma im_bound_SL (γ : SL(2, ℤ)) (z : ℍ) :
    (γ • z).im ≤ z.im ∨ (γ • z).im ≤ 1 / z.im := by
  have one {d : ℤ} (h : d ≠ 0) : (1 : ℝ) ≤ (d : ℝ)^2 := by
    rw [one_le_sq_iff_one_le_abs]
    exact_mod_cast Int.one_le_abs h

  rw [im_smul_SL]
  by_cases hc : γ 1 0 = 0
  · left
    refine div_le_self z.im_pos.le ?_
    have hd : γ 1 1 ≠ 0 := by
      intro he
      have := γ.det_coe
      rw [Matrix.det_fin_two, hc, he] at this
      simp at this
    simpa [denom_SL, hc, pow_two] using one hd
  right
  rw [div_le_div_iff₀ (normSq_denom_pos _ z.im_ne_zero) z.im_pos, one_mul, ← pow_two]
  calc
    _ ≤ (γ 1 0 : ℝ)^2 * z.im^2 :=
      le_mul_of_one_le_left (sq_nonneg _) (one hc)
    _ ≤ _ := by rw [← mul_pow]; exact c_mul_im_sq_le_normSq_denom γ z

variable {m n : ℕ}

lemma le_im_heckeZ (h : Hecke m) (z : ℍ) : z.im / m ≤ (heckeZ h z).im := by
  rw [im_heckeZ h]
  have hd : (0 : ℝ) < h.d := by exact_mod_cast h.d_pos
  exact div_le_div₀ (mul_nonneg (by positivity) z.im_pos.le)
    (le_mul_of_one_le_left z.im_pos.le (by exact_mod_cast h.a_pos)) hd
    (by exact_mod_cast h.d_le)

lemma high_unique {z : ℍ} (hz : 1 < z.im) (hn : 0 < n) (hm : m ≤ n)
    (h : Hecke m) (he : j (heckeZ h z) = j (heckeZ (Hecke.high hn) z)) :
    m = n ∧ h = Hecke.high h.pos := by
  obtain ⟨γ, hγ⟩ := j_eq_iff.mp he
  have ht := im_bound_SL γ (heckeZ h z)
  rw [hγ, im_high] at ht
  have hm' : (0 : ℝ) < m := by exact_mod_cast h.pos

  rcases ht with ht|ht
  · rw [im_heckeZ] at ht
    replace ht := ht.trans (div_le_self (by positivity) (by exact_mod_cast h.d_pos))
    have ht' : n ≤ h.a := by exact_mod_cast (le_of_mul_le_mul_right ht z.im_pos)
    have ha := h.a_le
    refine ⟨by omega, Hecke.of_d_one ?_⟩
    exact Nat.eq_of_mul_eq_mul_left h.a_pos (by rw [h.ad, mul_one]; omega)

  refine False.elim (ht.not_gt ?_)
  calc
    _ ≤ 1 / (z.im / m) := one_div_le_one_div_of_le (by positivity) (le_im_heckeZ h z)
    _ ≤ (m : ℝ) := by rw [one_div_div]; exact div_le_self hm'.le hz.le
    _ < m * z.im := lt_mul_of_one_lt_right hm' hz
    _ ≤ _ := by gcongr

lemma good_atIm : ∀ᶠ z in atImInfty, E₄ z ≠ 0 ∧ E₆ z ≠ 0 ∧ ‖E₄ z‖ ≤ 2 :=
  (limit_E₄.eventually_ne one_ne_zero).and ((limit_E₆.eventually_ne one_ne_zero).and
    (limit_E₄.norm.eventually (ge_mem_nhds (by norm_num))))

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular

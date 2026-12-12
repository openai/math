module

public import OAI.NumberTheory.Transcendence.Exponential.ME.Orbit
public import OAI.NumberTheory.Transcendence.Exponential.ME.State
import OAI.NumberTheory.Transcendence.Exponential.ME.Fourier

/-! # Arithmetic frames at Hecke neighbors

At each Hecke neighbor we equip the scaled point with a frame, and bound
its data (integrality and polynomial growth of all conjugates).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

local notation "ω" => 2 * π * I

namespace Seed

variable {θ : ℂ} (S : Seed θ) {n : ℕ}

/-- State data on Hecke tuples. -/
def state (n : ℕ) (X : Tuple) : FrameState :=
  ⟨X 0, X 1, S.x, X 2 * S.x + n * S.y⟩

lemma map_state (n : ℕ) (X : Tuple) {σ} (h : S.Fixes σ) :
    (S.state n X).map σ = S.state n (σ ∘ X) := by
  simp [state, FrameState.map, h.x, h.y]

def frame (g : Hecke n) : Frame :=
  let Q := S.base.step g
  (Q.s * S.x - ω * Q.z * (g.d * θ), g.d * θ)

lemma frame_ne (h : θ ≠ 0) (g : Hecke n) : S.frame g ≠ 0 := fun he =>
  mul_ne_zero (by exact_mod_cast g.d_pos.ne') h (congrArg Prod.snd he)

lemma frame_snd (hn : 0 < n) : (S.frame (Hecke.high hn)).2 = θ := by
  simp [frame, Hecke.high_d]

lemma frame_x (g : Hecke n) :
    xFn (S.frame g) (S.base.step g).z = (S.base.step g).s * S.x := by
  simp [frame, xFn]

lemma step_state (g : Hecke n) :
    (S.base.step g).state (S.frame g) = S.state n (S.base.tup g) := by
  unfold state Point.state
  rw [bFn, frame_x, S.base.tup_zero, S.base.tup_one, step_rel S.rel,
    inv_mul_cancel_left₀ (Point.step_ne S.hs g)]
  dsimp only [frame]
  congr 1
  ring

lemma state_clears :
    ∃ m : ℕ, 0 < m ∧ ∀ (n : ℕ) (g : Hecke n), (S.state n (S.base.tup g)).Clears m := by
  classical
  obtain ⟨m, hm, h⟩ := common_den {S.x, S.y} (by simp [S.x_alg, S.y_alg])
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at h
  refine ⟨m, hm, fun n g => ⟨S.int.tuple g 0, S.int.tuple g 1, h.1, ?_⟩⟩
  dsimp only [state]
  rw [mul_add, mul_left_comm, mul_left_comm (m : ℂ)]
  exact ((S.int.tuple g 2).mul h.1).add ((isIntegral_natCast n).mul h.2)

end Seed

lemma eventually_nat (x : ℝ) : ∀ᶠ n : ℕ in atTop, x ≤ n :=
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)

lemma norm_q (z : ℂ) : ‖qmap z‖ = Real.exp (-(2 * π * z.im)) := by
  rw [qmap, Function.Periodic.norm_qParam]
  congr 1; ring

private lemma exp_bound (z : ℍ) :
    (1 - ‖qmap z‖)⁻¹ ≤ 1 + 1 / z.im := by
  let t := Real.exp (2 * π * z.im)
  have ht : z.im ≤ t - 1 := by
    rw [le_sub_iff_add_le]
    exact le_trans (add_le_add_left (le_mul_of_one_le_left z.im_pos.le
      (show 1 ≤ 2 * π by linarith [Real.two_le_pi])) 1) (Real.add_one_le_exp _)
  rw [norm_q, Real.exp_neg, UpperHalfPlane.coe_im]
  have he : (1 - t⁻¹)⁻¹ = 1 + 1 / (t-1) := by
    have ht' : 0 < t - 1 := z.im_pos.trans_le ht
    rw [show 1 - t⁻¹ = (t-1)/t by rw [sub_div, one_div, div_self (Real.exp_pos _).ne'],
      inv_div]
    field_simp
    ring
  rw [he]
  gcongr

private lemma eis_growth (z : ℍ) (p : ℕ) (hp : p ≤ 5) (c : ℤ) :
    ∀ᶠ n in atTop, ∀ g : Hecke n, ‖eis p c (qmap (heckeZ g z))‖ ≤ (n : ℝ)^15 := by
  filter_upwards [eventually_nat 1, eventually_nat (1 + 1 / z.im),
    eventually_nat ((1 + |(c : ℝ)|) * (p+1).factorial)] with n hn hz hc g

  have hq : (1 - ‖qmap (heckeZ g z)‖)⁻¹ ≤ (n : ℝ)^2 := by
    refine (exp_bound _).trans ?_
    calc
      _ ≤ n + 1 / (z.im / n) := by gcongr; exact le_im_heckeZ _ _
      _ = n * (1 + 1 / z.im) := by rw [one_div_div]; ring
      _ ≤ _ := by rw [pow_two]; gcongr

  refine (norm_eis_le _ _ (norm_qmap_lt _)).trans ?_
  rw [div_eq_mul_inv, ← inv_pow]
  have hp' := sub_nonneg.mpr (norm_qmap_lt (heckeZ g z)).le
  calc
    _ ≤ (n : ℝ) * ((n : ℝ)^2)^(p+2) := by gcongr
    _ ≤ _ := by rw [← pow_mul, ← pow_succ']; exact pow_le_pow_right₀ hn (by omega)

namespace Point

lemma step_growth (P : Point) :
    ∀ᶠ n in atTop, ∀ g : Hecke n, ‖(P.step g).s‖ ≤ (n : ℝ)^2 := by
  filter_upwards [eventually_nat ‖P.s‖] with n hn g
  rw [step_s, norm_mul, norm_natCast, pow_two]
  gcongr
  exact g.a_le

lemma tuple_growth (P : Point) :
    ∀ᶠ n in atTop, ∀ (g : Hecke n) i, ‖P.tup g i‖ ≤ (n : ℝ)^27 := by
  filter_upwards [eventually_nat 2, step_growth P, eis_growth P.z 3 (by decide) 240,
    eis_growth P.z 5 (by decide) (-504), eis_growth P.z 1 (by decide) (-24),
    eventually_nat ‖P.s^2 * E2 P.z‖] with n hn hs h4 h6 h2 hc g i

  have bound (e : ℕ) (x : ℂ) (hx : ‖x‖ ≤ (n : ℝ)^15) :
      ‖(P.step g).s ^ e * x‖ ≤ (n : ℝ)^(2 * e + 15) := by
    rw [norm_mul, norm_pow, pow_add, pow_mul]
    gcongr; exact hs g
  have h1 : (1 : ℝ) ≤ n := by linarith
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · rw [tup_zero, A, step_z, inQ_E4.eq]
    exact (bound _ _ (h4 g)).trans (pow_le_pow_right₀ h1 (by decide))
  · rw [tup_one, B, step_z, inQ_E6.eq]
    exact bound _ _ (h6 g)
  · rw [tup_two_holo, step_z, inQ_E2.eq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul (n : ℂ), norm_natCast]
    calc
      _ ≤ (n : ℝ) ^ 19 + n * (n : ℝ) := add_le_add (bound 2 _ (h2 g))
        (mul_le_mul_of_nonneg_left hc (by positivity))
      _ ≤ (n : ℝ) ^ 19 + (n : ℝ) ^ 19 := by rw [← pow_two]; gcongr; decide
      _ ≤ (n : ℝ) ^ 20 := by rw [← two_mul, pow_succ' _ 19]; gcongr
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)

end Point

namespace Seed

variable {θ : ℂ} (S : Seed θ)

private lemma state_growth_one (σ : ℂ ≃ₐ[ℚ] ℂ) :
    ∀ᶠ n in atTop, ∀ g : Hecke n,
      ((S.state n (S.base.tup g)).map σ).Bound ((n : ℝ)^29) := by
  obtain ⟨P, hP⟩ := Point.conjugate S.hs σ
  filter_upwards [P.tuple_growth, eventually_nat ‖σ S.x‖, eventually_nat ‖σ S.y‖,
    eventually_nat 2] with n hb hx hy hn g
  obtain ⟨g', hg⟩ := hP.tuple g
  unfold state FrameState.map
  simp only [map_add, map_mul, map_natCast, hg]
  have h1 : (1 : ℝ) ≤ n := by linarith
  have h27 : (n : ℝ) ^ 27 ≤ (n : ℝ) ^ 29 := pow_le_pow_right₀ h1 (by decide)
  refine ⟨(hb g' 0).trans h27, (hb g' 1).trans h27,
    hx.trans (le_self_pow₀ h1 (by decide)), (norm_add_le _ _).trans ?_⟩
  rw [norm_mul, norm_mul, norm_natCast]
  calc
    _ ≤ (n : ℝ) ^ 27 * n + n * (n : ℝ) := by gcongr; exact hb g' 2
    _ ≤ (n : ℝ) ^ 28 + (n : ℝ) ^ 28 := by rw [← pow_succ, ← pow_two]; gcongr; decide
    _ ≤ _ := by rw [← two_mul, pow_succ' _ 28]; gcongr

theorem state_growth :
    ∀ᶠ n in atTop, ∀ g : Hecke n, ∀ σ : ℂ ≃ₐ[ℚ] ℂ,
      ((S.state n (S.base.tup g)).map σ).Bound ((n : ℝ)^29) := by
  filter_upwards [(eventually_all_finset S.reps).mpr (fun σ _ => S.state_growth_one σ)]
    with n hb g σ
  obtain ⟨τ, hτ, hf⟩ := S.reps_spec σ
  obtain ⟨g', hg⟩ := hf.base.tuple g
  have he : (S.state n (S.base.tup g)).map σ = (S.state n (S.base.tup g')).map τ := by
    have hg' : (τ.symm * σ) ∘ S.base.tup g = S.base.tup g' := funext hg
    rw [← hg', ← S.map_state _ _ hf]
    ext <;> exact (τ.apply_symm_apply _).symm
  rw [he]
  exact hb τ hτ g'

end Seed
end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
